# MLDSA44FaultLimits — machine-checked statements

Lean 4 formalization of the mathematical statements in *Fault Limits of
Key-Bound Masked Publication for ML-DSA-44: Cross-ISA Counterexamples, Key
Recovery, and a Hardened Release Decision* (Feretzakis, Papaspyridis), and of
the release code printed in Fig. 2 of the IEEE ESL letter *Fault-Exposed
ML-DSA-44 Candidates in Embedded Output Buffers: Measuring the Release
Decision* (same authors).

The paper is mainly empirical. This development checks the statements that
are mathematical: the key binding of masked publication, the equality tokens,
an abstract single-fault model of the release decision, the key-recovery
algebra, the counter-residue check, and the numerical identities. It does
**not** check any fault-campaign count, cost figure, emulation result or
property of the compiled binaries.

## Build and check

Requirements: Lean `v4.33.1` (see `lean-toolchain`); the development also
builds unchanged under `v4.33.0`. No Mathlib, no other dependencies.

```sh
lake build                       # compiles and kernel-checks every proof
lake env lean Audit.lean         # prints the axioms of each main theorem
# optional: replay the whole environment, including Lean core, in the kernel
LEAN_PATH=.lake/build/lib/lean:$(lean --print-prefix)/lib/lean \
  leanchecker --fresh MLDSA44FaultLimits
```

Trusted base: the Lean 4 kernel and the three standard axioms `propext`,
`Classical.choice`, `Quot.sound`. Every theorem uses a subset of these
(`AXIOMS.txt`); there is no `sorry`, `native_decide`, `axiom` declaration or
native code. Under both Lean 4.33.0 and 4.33.1, `lake build` completed, the
audit printed exactly `AXIOMS.txt`, and `leanchecker --fresh` on the full
library exited with status 0. Lean 4.33.1 contains kernel soundness fixes,
so it is the pinned version.

## Claims covered

| Paper | Statement | Lean | Assumed (explicit hypotheses) |
|---|---|---|---|
| §4 Key transcripts | Fixed-length fields make the KDF input injective in (b, E, c̃) | `KeyBinding.kdfInput_injective` | — |
| §4 | Evidence or challenge mismatch ⇒ k_out ≠ k_in | `KeyBinding.key_binding` | no KDF collision on the two inputs |
| §4, Alg. 1 | Matching keys expose the accepted encoding | `KeyBinding.release_correct` | — |
| §4 | Bypassing the final comparison publishes C ⊕ S(k_in) ⊕ S(k_out); it equals C iff the streams agree, and after an evidence or challenge mismatch it differs from C | `KeyBinding.bypass_publishes`, `bypass_restores_iff`, `bypass_scrambled`, `mismatch_bypass_scrambled` | no KDF collision; distinct streams for distinct keys |
| §7, §8 | An incoming key equal to a public value (zero key, keyless stream) lets anyone decode all of B | `KeyBinding.public_key_decodes` | — |
| §8 | Two absorbs of the same key at one sponge position cancel (k ⊕ k = 0) | `KeyBinding.double_absorb_cancels` | XOR-absorb model of the rate |
| §4 | A mismatch cannot cancel in an OR accumulator (bytes or words, forward or reverse) | `Accumulators.orToken_eq_zero_iff`, `orAcc_eq_zero_iff`, `orAcc_reverse_eq_zero_iff` | inputs of equal length; accumulator ≥ 8 bits for bytes |
| §9 | The sum-of-XOR token is zero only on equality iff n·255 < 2^w | `Accumulators.sumToken_eq_zero_iff`, `sumToken_collision`, `sumToken_sound_iff`, `sumToken32_max_length` | inputs of equal length n |
| `src/w5h/w6.c` l. 526–530 | `ok_mask` returns `0xFFFFFFFF` for a zero token and `0` for every other 32-bit token | `EvaluatedCode.okMaskC_exact` | — |
| `src/w5h/w6.c` l. 501–524 | `ev_token_fwd` / `ev_token_bwd` (32-bit OR / sum of byte XORs over the 56-byte record, with iteration count) are zero only on equality; a loop that ran other than 56 times gives a non-zero token | `EvaluatedCode.tokFwdC_sound`, `tokBwdC_sound`, `withCount_short` | 56-byte records; loop count `cnt < 2³²` (a `uint32_t`) |
| Letter Fig. 2; `W5_hardened` l. 532–578 | With equal evidence the release publishes the candidate, `L = 2420`, `rc = 0` | `EvaluatedCode.code_correct` (`ReleaseFig2.fig2_correct`) | — |
| Letter Fig. 2; `W5_hardened` | Different 56-byte records + any single fault in the early branch, `t1`, `t2`, `m1`, `m2`, `m` or one AND of the copy ⇒ `B` untouched or all-zero, `rc = −1`, `L` untouched or 99 (the outcome of the eighteen early-branch cases of the sweep) | `EvaluatedCode.code_single_fault_safe` (`ReleaseFig2.fig2_single_fault_safe`) | — (model starts after `inspect`) |
| Letter §VI Limitations | The only single fault that publishes the candidate overwrites the shared evidence record with its expected value; two token faults also publish it | `EvaluatedCode.code_only_evidence_fault_releases`, `code_evidence_fault_releases`, `code_two_faults_release` | for `code_only_evidence_fault_releases`: different 56-byte records; the candidate has a non-zero byte (an all-zero candidate equals the zeroed output); an evidence overwrite keeps 56 bytes, as the C array does |
| §4 Key transcripts; `w6.c` l. 35–41 | The three stage constants have weight 32 and each is the XOR of its four step words; the twelve step words have weight 28–36; any two of these 15 values differ in ≥ 21 bits (attained); a stage word equals its constant iff all four rows pass, and otherwise differs from it in ≥ 26 bits | `StageConstants.*` | — |
| §9 | W5 checked: one fault on the decision releases the full candidate with success status | `ReleaseDecision.w5Checked_one_fault_releases` | — |
| §9 | W5 hardened, evidence different from its expected value (ev ≠ exp): any single fault (early branch, either token, either mask, one AND in the copy) leaves B all-zero and no success status | `ReleaseDecision.w5Hardened_one_fault_safe`, `accImpl_one_fault_safe` | tokens zero only on equality (`accImpl_one_fault_safe` instead: records of equal length n with n·255 < 2³²); mask = all-ones for 0 and 0 otherwise; a separate early comparison, if used, accepts only equal records |
| §9 | With a shared early branch the single-fault bound is exact: two faults release. With a separate early comparison three faults release; whether two can is not checked | `ReleaseDecision.w5Hardened_two_faults_release`, `w5Hardened_three_faults_release` | mask = all-ones for 0 and 0 otherwise |
| §6 F2a | Unaffected row: z_j − z′_j = (c − c′)s_{1,j}; recovery if c − c′ is a unit | `KeyRecovery.differential_relation`, `recover_row`, `recover_unaffected_rows` | invertibility of c − c′; for `recover_unaffected_rows` also z = y + c·s₁ for both signatures and a mask fault that changes only row r |
| §6 F2a | One faulted row ⇒ 3 rows = 768 coefficients; faults in distinct rows ⇒ all 1,024 | `KeyRecovery.one_row_fault_recovers_three`, `distinct_rows_cover`, `distinct_rows_recover_all` | for `distinct_rows_recover_all`: z = y + c·s₁ for the three signatures, each mask fault changes only its own row, and c − c₁ and c − c₂ are invertible |
| §6 F2c-prime | Known mask ⇒ s₁ = (z − y)/c; 51 candidate counters in {0,…,200} | `KeyRecovery.recover_from_known_mask`, `Counter.f2c_prime_candidates` | invertibility of c |
| §7 trial 64 | κ ∈ 4ℕ; 51 unreachable; 36→39 flips bits 0–1; nonce sets disjoint | `Counter.reachable_iff`, `fifty_one_unreachable`, `trial64_*` | — |
| §7 | The κ ≡ 0 (mod 4) check detects exactly the faults that change κ mod 4 | `Counter.residue_check_detects_iff`, `single_bit_detected_iff`, `adjacent_bits_detected_iff` | fault-free κ ≡ 0 (mod 4); at least one flipped bit for adjacent upsets |
| FIPS 204 | 2,420-byte signature, 1,312/2,560-byte keys, 20,480 key bits, 1,024 coefficients | `MLDSA44.sigBytes_eq`, `sigBytes_split`, `skBytes_eq`, `packed_key_bits`, `s1_coefficients` | — |
| Abstract, §6, §9, letter | Wilson upper endpoints 1.88 %, 0.95 %, 0.27 %, 0.32 % for 0/200, 0/400, 0/1,400, 0/1,199–1,200 | `Numbers.wilson_zero_*` | Wilson formula at p̂ = 0; z² ∈ [3.8414588, 3.8414589], checked at both ends (Z = 10⁷·z² is a natural number); since z²/(n + z²) increases with z², the values hold for every z² in between, including the true 3.84145882… (this monotonicity step is not formalized) |
| §5, §7, §9, S3, S5, letter, O1 | Arithmetic identities between reported figures (incl. 3,600/14,400 O1 trials, the bit-11 pointer flip: 2,048 and 372 bytes) | `Numbers.*` | — |

The last column lists the hypotheses of the named theorems that the Statement
column does not already state. The `ReleaseFig2` theorems in parentheses are
the abstract forms; `EvaluatedCode` discharges their token and mask hypotheses
for the evaluated code.

## Observations from the formalization

1. **Mask specification (§9; supplement; Fig. 2: `t==0 ? ~0 : 0`).** The
   single-fault result needs masks that are all-ones for a zero token **and
   zero otherwise**. A mask that is all-ones only for a zero token is not
   enough: `weak_mask_spec_insufficient` gives such a mask (0xFE for every
   non-zero token) and a faulty record for which one fault publishes a
   non-zero candidate byte; every even byte b passes, since b ∧ 0xFE = b.
2. **Bypass (§4).** Distinct KDF outputs give k_out ≠ k_in. For bypassing the
   final comparison to scramble the candidate, the two keys must also expand
   to distinct streams (`bypass_restores_iff`).
3. **Backward token (§9).** The sum-of-XOR token is a sound equality test iff
   n·255 < 2^w. With the 32-bit accumulator and the 56-byte record of the code
   this holds (56·255 < 2^32); an 8-bit sum would fail at n = 2. The source
   comment "non-negative terms cannot cancel" holds only for this reason.
4. **Counter check (§7).** The proposed κ ≡ 0 (mod 4) check detects a fault
   iff it changes κ mod 4: it misses every single-bit or adjacent upset that
   starts at bit 2 or above.
5. **Iteration-count checks (§9).** The single-fault result does not depend on
   them: a fault may set either token to any value, and safety comes from the
   other channel. They matter only beyond the single-fault model.

## Not covered

All fault-campaign outcomes and counts, Wilson intervals with non-zero counts,
costs, stack measurements, the emulator and its observer, the correspondence
between the abstract models and the compiled RV32IMC/Cortex-M3 binaries,
SHAKE256 and every computational assumption, the NTT and `SampleInBall`, the
solver's coefficient bound and t₁ check, and the Bruinderink–Pessl result that
s₁ suffices to sign.

## Source checked

`src/w5h/w6.c`, SHA-256 `2929056e4385a92e393dd2b81fdd444d40e327531f0ed3138e2dfb0f080b56ee`
(`ok_mask`, `ev_token_fwd`, `ev_token_bwd`, `publish_masked`, `W5_hardened`,
the stage constants). The Lean definitions transcribe these functions; the
correspondence between the transcription and the compiled binaries is what the
disassembly checks and the fault sweeps test.

## Use of generative AI

The authors directed this development and reviewed, for every statement listed
in Table S16 of the preprint and Section S7 of the ESL supplement, that the Lean
statement matches the paper's claim; this correspondence is a modelling choice
that the kernel does not check. Claude Opus 5.5 (Anthropic, Claude desktop
application, Cowork) wrote the Lean development, and the Lean kernel checks
every proof.

## License

Apache License 2.0 (`LICENSE`). Copyright 2026 securagen.ai P.C.
Citation metadata: `CITATION.cff` and `.zenodo.json`.
