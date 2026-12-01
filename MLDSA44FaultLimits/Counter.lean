/-
The accepting counter κ (paper §7, adjacent-bit trial 64, and §6 F2c-prime).

ML-DSA-44 starts κ at 0 and advances it by ℓ = 4 per attempt. The paper notes
that a release-time check `κ ≡ 0 (mod ℓ)` would have rejected the trial-64
output (stored counter 51) but cannot detect faults that preserve the residue.

* `reachable_iff`, `fifty_one_unreachable`, `trial64_*`: the facts of the trial.
* `residue_check_detects_iff`: an XOR fault pattern `x` on κ is detected by the
  check exactly when `x mod 4 ≠ 0`.
* `single_bit_detected_iff`: a single-bit upset is detected iff it hits bit 0
  or bit 1.
* `adjacent_bits_detected_iff`: an adjacent `m`-bit upset starting at bit `j`
  is detected iff `j < 2` — so the check misses every single-bit and adjacent
  upset that starts at bit 2 or above.
* `f2c_prime_candidates`: the solver's enumeration `κ ∈ {0, 4, …, 200}` has 51
  values.
-/
import MLDSA44FaultLimits.Params

namespace MLDSA44FaultLimits.Counter

/-- κ after `a` rejected attempts. -/
def kappa (a : Nat) : Nat := MLDSA44.l * a

theorem reachable_iff (κ : Nat) : (∃ a, kappa a = κ) ↔ κ % 4 = 0 := by
  unfold kappa MLDSA44.l
  constructor
  · rintro ⟨a, rfl⟩; omega
  · intro h; exact ⟨κ / 4, by omega⟩

theorem fifty_one_unreachable : ¬ ∃ a, kappa a = 51 := by
  rw [reachable_iff]; decide

/-- Trial 64: the counter changed from 36 to 39 (bits 0 and 1 flipped), three
further attempts stored 51, and the clean reference accepted at 60. The two
nonce sets `{51,…,54}` and `{60,…,63}` are disjoint. -/
theorem trial64_flip : (36 : Nat) ^^^ 3 = 39 ∧ 36 % 4 = 0 ∧ 39 % 4 = 3 := by decide
theorem trial64_stored : 39 + 3 * MLDSA44.l = 51 := by decide
theorem trial64_reference_reachable : ∃ a, kappa a = 60 := ⟨15, rfl⟩
theorem trial64_nonces_disjoint : ∀ i < 4, ∀ j < 4, 51 + i ≠ 60 + j := by decide

/-- The residue check detects an XOR fault pattern `x` iff `x` changes κ mod 4. -/
theorem residue_check_detects_iff (κ x : Nat) (hκ : κ % 4 = 0) :
    (κ ^^^ x) % 4 ≠ 0 ↔ x % 4 ≠ 0 := by
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4, Nat.xor_mod_two_pow, ← h4, hκ, Nat.zero_xor]

/-- `2^j mod 4` vanishes exactly from bit 2 on. -/
theorem two_pow_mod_four_ne_zero_iff (j : Nat) : 2 ^ j % 4 ≠ 0 ↔ j < 2 := by
  match j with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
      rw [Nat.pow_add]
      have : (2 : Nat) ^ 2 = 4 := rfl
      rw [this]
      constructor
      · intro h; exact absurd (by omega) h
      · intro h; omega

/-- **Single-bit upsets.** Detected by the residue check iff the flipped bit is
0 or 1. -/
theorem single_bit_detected_iff (κ j : Nat) (hκ : κ % 4 = 0) :
    (κ ^^^ 2 ^ j) % 4 ≠ 0 ↔ j < 2 := by
  rw [residue_check_detects_iff κ _ hκ, two_pow_mod_four_ne_zero_iff]

/-- **Adjacent upsets.** Flipping `m ≥ 1` adjacent bits starting at bit `j`
(pattern `(2^m − 1)·2^j`) is detected iff `j < 2`. -/
theorem adjacent_bits_detected_iff (κ m j : Nat) (hm : 0 < m) (hκ : κ % 4 = 0) :
    (κ ^^^ ((2 ^ m - 1) * 2 ^ j)) % 4 ≠ 0 ↔ j < 2 := by
  rw [residue_check_detects_iff κ _ hκ]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hP : 2 ^ (m' + 1) = 2 ^ m' * 2 := Nat.pow_succ 2 m'
  have hpos : 0 < 2 ^ m' := Nat.two_pow_pos m'
  match j with
  | 0 =>
      simp only [Nat.pow_zero, Nat.mul_one, hP]
      constructor
      · intro _; decide
      · intro _; omega
  | 1 =>
      simp only [Nat.pow_one, hP]
      constructor
      · intro _; decide
      · intro _; omega
  | k + 2 =>
      have hQ : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [Nat.pow_add]
      rw [hQ, ← Nat.mul_assoc]
      constructor
      · intro h; exact absurd (by omega) h
      · intro h; omega

/-- F2c-prime enumerates the reachable counters up to 200: 51 values. -/
theorem f2c_prime_candidates :
    ((List.range 201).filter (fun κ => κ % 4 = 0)).length = 51 := by decide

end MLDSA44FaultLimits.Counter
