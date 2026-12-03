/-
Numerical statements of the paper: Wilson upper endpoints for zero counts and
arithmetic identities between reported figures. These are consistency checks
of the printed numbers, not results about the design.

Wilson endpoints. For 0 successes in `n` trials the two-sided Wilson upper
endpoint is `z²/(n + z²)` (the textbook formula at `p̂ = 0`; this identity is
not re-derived here). The only numerical input is the bracket
`3.8414588 ≤ z² ≤ 3.8414589` for `z = Φ⁻¹(0.975) = 1.95996398…`; with `z²`
written as `Z/10⁷`, the endpoint is `Z/(n·10⁷ + Z)`. A value printed as
`p.pq %` must lie in `[p.pq − 0.005, p.pq + 0.005) %`.

`Z` ranges over the naturals, so each theorem checks the two ends of the
bracket, `Z = 38414588` and `Z = 38414589`. Since `x/(n + x)` increases with
`x`, the printed value then holds for every `z²` in the bracket, including the
true value `3.84145882…`; this monotonicity step is not formalized.
-/
namespace MLDSA44FaultLimits.Numbers

/-- Bracket for `z² · 10⁷`. -/
def zsqLo : Nat := 38414588
def zsqHi : Nat := 38414589

/-- `0/200 → 1.88 %` (F2c-prime, per build). -/
theorem wilson_zero_200 : ∀ Z, zsqLo ≤ Z → Z ≤ zsqHi →
    1875 * (200 * 10 ^ 7 + Z) ≤ 100000 * Z ∧ 100000 * Z < 1885 * (200 * 10 ^ 7 + Z) := by
  intro Z h1 h2; unfold zsqLo zsqHi at *; omega

/-- `0/1,400 → 0.27 %` (F1 silent corruptions of W6d, pooled). -/
theorem wilson_zero_1400 : ∀ Z, zsqLo ≤ Z → Z ≤ zsqHi →
    265 * (1400 * 10 ^ 7 + Z) ≤ 100000 * Z ∧ 100000 * Z < 275 * (1400 * 10 ^ 7 + Z) := by
  intro Z h1 h2; unfold zsqLo zsqHi at *; omega

/-- `0/1,199 → 0.32 %` and `0/1,200 → 0.32 %` (Phase 3 library samples). -/
theorem wilson_zero_1199 : ∀ Z, zsqLo ≤ Z → Z ≤ zsqHi →
    315 * (1199 * 10 ^ 7 + Z) ≤ 100000 * Z ∧ 100000 * Z < 325 * (1199 * 10 ^ 7 + Z) := by
  intro Z h1 h2; unfold zsqLo zsqHi at *; omega

theorem wilson_zero_1200 : ∀ Z, zsqLo ≤ Z → Z ≤ zsqHi →
    315 * (1200 * 10 ^ 7 + Z) ≤ 100000 * Z ∧ 100000 * Z < 325 * (1200 * 10 ^ 7 + Z) := by
  intro Z h1 h2; unfold zsqLo zsqHi at *; omega

/-- `0/400 → 0.95 %` (letter: F2a and F2c′ upper bounds; O1). -/
theorem wilson_zero_400 : ∀ Z, zsqLo ≤ Z → Z ≤ zsqHi →
    945 * (400 * 10 ^ 7 + Z) ≤ 100000 * Z ∧ 100000 * Z < 955 * (400 * 10 ^ 7 + Z) := by
  intro Z h1 h2; unfold zsqLo zsqHi at *; omega

/-- The largest of the four Phase 3 sample endpoints is the `n = 1,199` one:
`Z/(1200·10⁷+Z) ≤ Z/(1199·10⁷+Z)`, by cross-multiplication. -/
theorem wilson_zero_1199_ge_1200 (Z : Nat) :
    Z * (1199 * 10 ^ 7 + Z) ≤ Z * (1200 * 10 ^ 7 + Z) :=
  Nat.mul_le_mul_left Z (by omega)

/-! ### Identities between reported figures -/

/-- Supplement S5: `9,679 = 2,420 + 2,420 + 4,838 + 1 = 4 · 2,420 − 1`. -/
theorem m3_partial_exposure_sites : 2420 + 2420 + 4838 + 1 = 9679 ∧ 4 * 2420 - 1 = 9679 := by
  decide

/-- §9 Phase 3 table: released counts, exhaustive trials and the scheduled totals. -/
theorem phase3_totals :
    34 + 34 + 35 + 51 = 154 ∧ 2 + 2 + 3 + 3 = 10 ∧
    260855 + 26888 + 214182 + 22560 = 524485 ∧ 262195 + 262290 = 524485 ∧
    262017 + 28032 + 215226 + 23586 = 528861 ∧ 264383 + 264478 = 528861 ∧
    524485 + 2399 + 17 = 526901 ∧ 528861 + 2399 + 17 = 531277 ∧
    1199 + 1200 = 2399 := by decide

/-- Hardened extra instructions: minimum and maximum over the four images. -/
theorem phase3_delta_instr :
    min (min 5369 2949) (min 5320 2893) = 2893 ∧ max (max 5369 2949) (max 5320 2893) = 5369 := by
  decide

/-- Supplement S3: net mask-consistency saving at `-O2`. -/
theorem phase_saving : 930684 + 144 - 7507 = 923321 := by decide

/-- §7 persistent faults: withheld-correct signatures and W6d silent corruptions;
pre-call use trace. -/
theorem persistent_totals :
    559 + 563 + 2875 = 3997 ∧ 559 + 3438 = 3997 ∧ 184 + 1 = 185 ∧ 18 + 39 + 209 = 266 := by
  decide

/-- §5: the W6d frame is 78.8 % smaller than W5 (528 vs 2,496 B) and the peak
4.2 % smaller (50,056 vs 52,232 B), each to one decimal. -/
theorem stack_percentages :
    7875 * 2496 ≤ (2496 - 528) * 10000 ∧ (2496 - 528) * 10000 < 7885 * 2496 ∧
    415 * 52232 ≤ (52232 - 50056) * 10000 ∧ (52232 - 50056) * 10000 < 425 * 52232 := by
  decide

/-- Campaign sizes: F1 `(500 + 200) · 2 = 1,400` per wrapper; F2c-prime
`200 · 2 · 2 = 800` (W1/W5) and `200 · 2 = 400` (W6d); Checkpoint A
`4 · (2 + 3 · 1) = 20`. -/
theorem campaign_sizes :
    (500 + 200) * 2 = 1400 ∧ 200 * 2 * 2 = 800 ∧ 200 * 2 = 400 ∧ 4 * (2 + 3 * 1) = 20 := by
  decide

/-- Letter and supplement (O1): 3,600 signing-phase faults per design,
14,400 trials with the controls, and 164 = 154 + 10 W5 checked releases. -/
theorem o1_totals :
    1400 + 1400 + 400 + 400 = 3600 ∧ 4 * 3600 = 14400 ∧ 154 + 10 = 164 := by decide

/-- O1, W5 checked hedged trial 151: flipping bit 11 of the saved pointer
`0x80000` gives `0x80800`, 2,048 bytes further; 372 signature bytes land in
`B` and 2,048 beyond it. -/
theorem o1_pointer_flip :
    (0x80000 : Nat) ^^^ 2 ^ 11 = 0x80800 ∧ 0x80800 - 0x80000 = 2048 ∧
    2420 - 2048 = 372 ∧ 372 + 2048 = 2420 := by decide

/-- W6d post-sign occurrences: the five-pattern mask-row retests total 221,375
and all six populations 659,762. -/
theorem w6d_post_sign_totals :
    170895 + 50480 = 221375 ∧
    170895 + 50480 + 188646 + 1882 + 227127 + 20732 = 659762 := by decide

end MLDSA44FaultLimits.Numbers
