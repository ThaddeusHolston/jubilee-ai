# Jubilee (`jubilee_ai` v1.0.0) Deployment Security & Hardware Isolation Guide

This document defines the non-negotiable hardware, cryptographic, and operational security boundaries for production multi-tenant deployments of **Jubilee (`jubilee_ai`)**. Every claim carries an explicit epistemic tag (`[PROVED in Lean 4]`, `[EMPIRICAL on Silicon]`, `[OBSTRUCTION]`, `[DESIGN SPEC]`, or `[UNMEASURED - ABSTAIN]`).

---

## 1. GPU L2 Cache Side-Channel Floor (`C.7`: `0.0286` Bits) & Mandatory Hardware Isolation

### 1.1 Empirical Hardware Boundary (`[EMPIRICAL on Silicon]` / `[OBSTRUCTION]`)

Software-only GPU cache scrubbing **does NOT provide 0-bit hardware L2 tenant confidentiality**:

- On live **NVIDIA Ada Lovelace L4** silicon (`50.33 MiB` L2, CUDA 13.0, Driver `620.70.06`):
  - **Unmitigated shared L2 (`CTRL_OFF`)**: `0.9862` bits mutual information (`914.8 bits/s` leakage).
  - **Linear 2×-L2 scrub + `cudaCtxResetPersistingL2Cache` (`M1` / Pass-5 C.7)**: retains a **`0.0286`-bit L2 cache timing floor** (Boss-4 L4 `M1`: `0.0255` bits; both exceed the `0.001`-bit kill bar by >25×).
  - **Randomized-stride L2/TLB scrub + quantized epoch jitter (`M4`)**: reduces leakage to `0.000351` bits (`95% CI [0.0, 0.000701]`, `9.86 ms` p50 mitigation latency) — strictly **bounded**, NOT proven 0-bit hardware privacy across arbitrary co-resident GPU microarchitectural channels (L2 set replacement policy, TLB state, memory controller bank conflicts, and shared power/frequency telemetry).
- **`[PROVED in Lean 4]` (`lean/SR47SiliconCertification.lean`)**:
  - `shared_l2_nonzero_distinguisher_witness`: Any shared-L2 channel retaining a distinguishable latency/state floor cannot be zeroed by tenant-A software post-processing alone.
  - `mig_physical_isolation_zero_l2_interference`: Hardware spatial partitioning (disjoint L2 slices & memory controllers per tenant) strictly enforces `0`-bit cache-state interference between co-resident tenants.

> **SECURITY RULE:** **NEVER** deploy multi-tenant workloads requiring strict cryptographic/tenant confidentiality on a shared, non-MIG GPU using software L2 scrubbers alone. Require **NVIDIA MIG (Multi-Instance GPU)** on supported datacenter GPUs or **dedicated physical GPU isolation** on non-MIG GPUs.

---

### 1.2 Exact NVIDIA MIG Provisioning Commands (A100 / H100 / H200 / B200)

NVIDIA MIG hardware-partitions SMs, **L2 cache slices**, memory controllers, and DRAM bandwidth across isolated GPU Instances (GIs). Use the commands below on MIG-capable GPUs (`A100`, `A30`, `H100`, `H200`, `B200`):

```bash
# 1. Inspect GPU index and verify MIG capability
nvidia-smi --query-gpu=index,name,mig.mode.current,mig.mode.pending --format=csv

# 2. Enable MIG mode on GPU 0 (requires host/GPU reset if not already active)
sudo nvidia-smi -i 0 -mig 1
# If pending != current, reset the GPU (ensure no processes are attached):
sudo nvidia-smi -i 0 --gpu-reset

# 3. List supported MIG GPU Instance (GI) profiles on this card
nvidia-smi mig -i 0 -lgip

# 4a. Provision isolated tenant slices — Example for A100-80GB / H100-80GB:
#     Creates two 1g.10gb slices + one 2g.20gb slice + one 3g.40gb slice with disjoint L2/DRAM
sudo nvidia-smi mig -i 0 -cgi 1g.10gb,1g.10gb,2g.20gb,3g.40gb -C

# 4b. Example for A100-40GB (7 identical 1g.5gb isolated tenant partitions):
# sudo nvidia-smi mig -i 0 -cgi 19,19,19,19,19,19,19 -C

# 5. List generated hardware MIG device UUIDs
nvidia-smi -L
# Output example:
#   GPU 0: NVIDIA H100 80GB HBM3 (UUID: GPU-...)
#     MIG 1g.10gb  Device 0: (UUID: MIG-xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx)
#     MIG 1g.10gb  Device 1: (UUID: MIG-yyyyyyyy-yyyy-yyyy-yyyy-yyyyyyyyyyyy)

# 6. Pin each tenant process/container strictly to its own MIG UUID (NEVER share UUIDs!)
CUDA_VISIBLE_DEVICES=MIG-xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx \
  python -m jubilee_ai.cli verify
```

#### Kubernetes / Container Runtime Binding (`[DESIGN SPEC]`)

1. Configure NVIDIA GPU Operator / Device Plugin with `mig-strategy=mixed` (or `single`):
   ```bash
   kubectl label nodes <node-name> nvidia.com/mig.config=all-1g.10gb --overwrite
   ```
2. Request exactly one exclusive MIG resource per tenant Pod (`nvidia.com/mig-1g.10gb: 1`), set `securityContext.allowPrivilegeEscalation: false`, and disable `MPS` (Multi-Process Service), because CUDA MPS **shares** L2 cache and address-translation resources across clients.

---

### 1.3 Non-MIG GPUs (NVIDIA L4, T4, L40S, Consumer RTX)

GPUs without hardware MIG support (including **NVIDIA L4**, where the `0.0286`-bit floor was empirically measured):

- **Single-Tenant / Physical-GPU-Per-Tenant Only:** Assign one entire physical GPU (`CUDA_VISIBLE_DEVICES=<gpu_idx>`) exclusively to a single trust domain.
- **Tenant Reassignment Reset:** Before reassigning a physical non-MIG GPU from Tenant A to Tenant B, terminate all Tenant A CUDA contexts, execute `sudo nvidia-smi --gpu-reset -i <gpu_idx>` (or reboot the VM/microVM), and verify zero lingering processes via `nvidia-smi pmon -c 1`.

---

## 2. Two-World Credential Custody (`D_audit ->> D_serve`)

1. **Strict Root Credential Isolation (`RootCredential`)**:
   - Store the 32-byte `RootCredential.secret_key` strictly inside the `D_audit` control plane (KMS / HSM / sealed Kubernetes Secret).
   - **NEVER** mount or pass `RootCredential.secret_key` into `D_serve` inference workers or Zone-U candidate proposers; exposing it breaks `T4I_blinded_bound` (VRF draw blindness) and allows forging `consolidate_to_class_w` consent tokens.
2. **Fail-Closed Receipt Auditing (`NEG_01..NEG_08`)**:
   - Always verify SR-47 and Wave 1/2 silicon receipts against an **independently stored** preregistered manifest file with strict kernel-hash, stage-completeness (`NEG_07`), and kill-bar (`NEG_08`) enforcement:
     ```bash
     jubilee-ai audit \
       --receipt sr47_live_receipt.json \
       --manifest sr47_frozen_manifest.json \
       --require-live-gpu \
       --verify-kernel-sha \
       --require-complete-stages \
       --require-kill-bars-passed
     ```
   - Never rely on self-reported manifest hashes inside the receipt alone (`NEG_01` + `NEG_06` fail closed if omitted or tampered), and never use hardcoded development root seeds (`DEV_CHECKSUM_ONLY`) when cryptographic non-repudiation is required — provision `RootCredential` seeds exclusively from an HSM/KMS secret store.
3. **GDPR Sticky Tombstone Custody (`D_audit` Metadata Minimization)**:
   - Sticky `C*` tombstones prevent post-excision role shadowing (`0` decoy admissions) by keeping Tombstoned IDs/role hashes strictly inside `D_audit` (`0` bytes in `D_serve`). Under strict GDPR data-minimization rules, key tombstones with opaque salted HMAC digests (never raw PII or user identifiers) so retaining anti-readmission state leaks zero subject identity.

---

## 3. Crash-Cut Durability (`C.6`) & Storage Stack Requirements

- **`[PROVED in Lean 4]` + `[EMPIRICAL on Silicon]`**: `AtomicWALStore` enforces 3-stage `wal.tmp -> fsync -> os.replace -> wal.log -> state.tmp -> fsync -> os.replace -> state.bin -> unlink(wal.log)` with monotonic anti-rollback recovery (`wal_epoch >= state_epoch`), verified across `400` byte-cut injections and `200` live OS `SIGKILL` / `TerminateProcess` subprocess crashes (`0` torn states, `0` broken hash chains).
- **Physical Power-Loss Scope (`[OBSTRUCTION]` / `[DESIGN SPEC]`)**: OS-level `os.fsync` and `SIGKILL` certification relies on the underlying storage controller honoring write barriers. For physical PDU power-cut guarantees in production:
  - Mount WAL directories on local POSIX filesystems with barriers enabled (`ext4` with `data=ordered,barrier=1` or `XFS`; avoid `nobarrier`, `async` NFS mounts, or volatile write-back RAM caches without battery backup).
  - Use enterprise Power-Loss-Protected (PLP) NVMe SSDs or UPS-backed hosts.

---

## 4. Known Impossibility Walls (Never Violate in Production)

| Wall / Boundary | Epistemic Status | Operational Rule |
|---|---|---|
| **Wall 4 (Transfer vs Blast)** | `[PROVED in Lean 4]` + `[EMPIRICAL on Silicon]` | Never couple mutable revocable skills across tasks; cross-task transfer enters strictly through frozen Class-W prior shrinkage (`ExactZGramLedger` `Shrink` mode). |
| **K-B5 (Predictive Cliff Probes Refuted)** | `[EMPIRICAL on Silicon]` / `[OBSTRUCTION]` | Do not add heuristic internal-pressure cliff alarms; enforce deductive hard `p4` QR-SVD spectral caps (`enforce_hard_p4_spectral_cap`) and Gain-Weighted Lemma C certificates. |
| **C.7 (L2 Cache Floor `0.0286` bits)** | `[EMPIRICAL on Silicon]` / `[OBSTRUCTION]` | Never claim 0-bit software-only GPU L2 confidentiality; enforce MIG or physical GPU isolation per tenant. |
| **SR-41 (External Sink-B Side Effects)** | `[OBSTRUCTION]` | `unlearn_skill()` algebraically excises internal model/KV/router state (`Hot == Cold`, `DelSHA == 0`) — it **cannot** erase already-transmitted external API calls, published logs, or third-party webhooks. |
| **MW-E4 Multi-GPU Bandwidth Overhead** | `[EMPIRICAL / BOUNDED]` | 5-lazy-limb `int64` exact FP32 all-reduce (`40 B/elem`) incurs **`20×` wire bandwidth vs BF16** (`2 B/elem`) and `15.13 ms` single-GPU compute on `1.44M` elements; deploy selectively where bitwise TP-invariance supersedes raw token throughput. |
