/-
Equality tokens used by the release decisions (paper §4 and §9).

* `orToken w as bs` — forward channel: bitwise OR of the bytewise XOR
  differences, accumulated in a `w`-bit word (W6d row checks, W5 hardened
  forward comparison).
* `sumToken w as bs` — backward channel: sum of the bytewise XOR differences
  modulo `2^w` (W5 hardened backward comparison).

Results
* `orToken_eq_zero_iff`: for `w ≥ 8` the OR token is zero exactly on equality
  — "a mismatch cannot cancel in either OR accumulator" (§4).
* `orAcc_eq_zero_iff`, `orAcc_reverse_eq_zero_iff`: the same for OR
  accumulation over `w`-bit words (the W6d forward and reverse row passes).
* `sumToken_eq_zero_iff`: the sum token is zero exactly on equality provided
  `n · 255 < 2^w` (no wrap-around).
* `sumToken_collision`: the bound is tight — if `2^w ≤ n · 255` there are
  unequal inputs of length `n` whose sum token is zero.
* `sumToken_sound_iff`: both directions together.
The paper should state the accumulator width `w` and the evidence length `n`
of the backward channel; the claim "zero only on complete equality" holds iff
`n · 255 < 2^w` (e.g. any evidence up to 16,843,009 bytes with `w = 32`).
-/
import MLDSA44FaultLimits.Basic

namespace MLDSA44FaultLimits.Accumulators

open MLDSA44FaultLimits

/-! ### Forward channel: OR of XOR differences -/

/-- OR-accumulated XOR differences in a `w`-bit word. -/
def orToken (w : Nat) : List Byte → List Byte → BitVec w
  | a :: as, b :: bs => (a ^^^ b).setWidth w ||| orToken w as bs
  | _, _ => 0

/-- Zero-extending a byte to `w ≥ 8` bits is zero only for the zero byte. -/
theorem setWidth_eq_zero_iff {w : Nat} (hw : 8 ≤ w) (x : Byte) :
    x.setWidth w = 0 ↔ x = 0 := by
  have hx : x.toNat < 2 ^ 8 := x.isLt
  have h8 : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h'
    apply BitVec.eq_of_toNat_eq
    simpa using h'
  · intro h; subst h; simp

theorem orToken_eq_zero_iff (w : Nat) (hw : 8 ≤ w) :
    ∀ (as bs : List Byte), as.length = bs.length → (orToken w as bs = 0 ↔ as = bs)
  | [], [], _ => by simp [orToken]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have ih := orToken_eq_zero_iff w hw as bs (by simpa using h)
      show (a ^^^ b).setWidth w ||| orToken w as bs = 0 ↔ a :: as = b :: bs
      rw [List.cons_eq_cons]
      exact BitVec.or_eq_zero_iff.trans
        (and_congr ((setWidth_eq_zero_iff hw _).trans BitVec.xor_eq_zero_iff) ih)

/-- Word version (W6d row checks compare 32-bit coefficients): OR of XOR
differences of `w`-bit words. -/
def orAcc {w : Nat} : List (BitVec w) → List (BitVec w) → BitVec w
  | a :: as, b :: bs => (a ^^^ b) ||| orAcc as bs
  | _, _ => 0

theorem orAcc_eq_zero_iff {w : Nat} :
    ∀ (as bs : List (BitVec w)), as.length = bs.length → (orAcc as bs = 0 ↔ as = bs)
  | [], [], _ => by simp [orAcc]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have ih := orAcc_eq_zero_iff as bs (by simpa using h)
      show (a ^^^ b) ||| orAcc as bs = 0 ↔ a :: as = b :: bs
      rw [List.cons_eq_cons]
      exact BitVec.or_eq_zero_iff.trans (and_congr BitVec.xor_eq_zero_iff ih)

/-- The reverse pass is equally exact: reversing both inputs changes nothing. -/
theorem orAcc_reverse_eq_zero_iff {w : Nat} (as bs : List (BitVec w))
    (h : as.length = bs.length) : orAcc as.reverse bs.reverse = 0 ↔ as = bs := by
  rw [orAcc_eq_zero_iff as.reverse bs.reverse (by simp [h]), List.reverse_inj]

/-- Completeness: equal inputs give a zero OR token. -/
theorem orToken_self (w : Nat) : ∀ l : List Byte, orToken w l l = 0
  | [] => rfl
  | a :: l => by
      show (a ^^^ a).setWidth w ||| orToken w l l = 0
      rw [orToken_self w l, BitVec.xor_self]
      simp

/-! ### Backward channel: sum of XOR differences modulo `2^w` -/

/-- Sum of the XOR differences, modulo `2^w`. -/
def sumToken (w : Nat) : List Byte → List Byte → BitVec w
  | a :: as, b :: bs => (a ^^^ b).setWidth w + sumToken w as bs
  | _, _ => 0

/-- Completeness: equal inputs give a zero sum token. -/
theorem sumToken_self (w : Nat) : ∀ l : List Byte, sumToken w l l = 0
  | [] => rfl
  | a :: l => by
      show (a ^^^ a).setWidth w + sumToken w l l = 0
      rw [sumToken_self w l, BitVec.xor_self]
      simp

/-- The same sum over the natural numbers (no wrap-around). -/
def natSum : List Byte → List Byte → Nat
  | a :: as, b :: bs => (a ^^^ b).toNat + natSum as bs
  | _, _ => 0

theorem sumToken_toNat (w : Nat) :
    ∀ (as bs : List Byte), (sumToken w as bs).toNat = natSum as bs % 2 ^ w
  | [], _ => by simp [sumToken, natSum]
  | _ :: _, [] => by simp [sumToken, natSum]
  | a :: as, b :: bs => by
      simp only [sumToken, natSum, BitVec.toNat_add, BitVec.toNat_setWidth,
        sumToken_toNat w as bs]
      rw [← Nat.add_mod]

theorem natSum_le : ∀ (as bs : List Byte), as.length = bs.length → natSum as bs ≤ as.length * 255
  | [], [], _ => by simp [natSum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have ih := natSum_le as bs (by simpa using h)
      have hab : (a ^^^ b).toNat < 2 ^ 8 := (a ^^^ b).isLt
      simp only [natSum, List.length_cons]
      have : (a ^^^ b).toNat ≤ 255 := by omega
      rw [Nat.succ_mul]
      omega

theorem natSum_eq_zero_iff :
    ∀ (as bs : List Byte), as.length = bs.length → (natSum as bs = 0 ↔ as = bs)
  | [], [], _ => by simp [natSum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have ih := natSum_eq_zero_iff as bs (by simpa using h)
      simp only [natSum, List.cons.injEq, Nat.add_eq_zero_iff]
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        apply BitVec.xor_eq_zero_iff.mp
        apply BitVec.eq_of_toNat_eq
        simpa using h1
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨by simp [BitVec.xor_self], h2⟩

/-- **Soundness without wrap-around.** If `n · 255 < 2^w`, the sum token is
zero exactly when the inputs are equal. -/
theorem sumToken_eq_zero_iff (w : Nat) (as bs : List Byte) (hlen : as.length = bs.length)
    (hbound : as.length * 255 < 2 ^ w) : sumToken w as bs = 0 ↔ as = bs := by
  have hle := natSum_le as bs hlen
  have hz : sumToken w as bs = 0 ↔ natSum as bs = 0 := by
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [sumToken_toNat, Nat.mod_eq_of_lt (by omega)] at h'
      simpa using h'
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [sumToken_toNat, h]
      simp
  rw [hz, natSum_eq_zero_iff as bs hlen]

/-- `n` zero bytes. -/
def zeros (n : Nat) : List Byte := List.replicate n 0

/-- Any target `T ≤ 255·n` is the XOR-difference sum of some `n` bytes against
`n` zero bytes. -/
theorem exists_bytes_with_sum : ∀ (n T : Nat), T ≤ n * 255 →
    ∃ as : List Byte, as.length = n ∧ natSum as (zeros n) = T
  | 0, T, h => ⟨[], rfl, by simp [natSum]; omega⟩
  | n + 1, T, h => by
      obtain ⟨as, hlen, hsum⟩ := exists_bytes_with_sum n (T - min T 255)
        (by rw [Nat.succ_mul] at h; omega)
      refine ⟨BitVec.ofNat 8 (min T 255) :: as, by simp [hlen], ?_⟩
      have hx : (BitVec.ofNat 8 (min T 255) ^^^ (0 : Byte)).toNat = min T 255 := by
        have h0 : (BitVec.ofNat 8 (min T 255) ^^^ (0 : Byte)) = BitVec.ofNat 8 (min T 255) :=
          BitVec.xor_zero
        rw [h0, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right T 255) (by decide))
      simp only [zeros, List.replicate_succ, natSum] at hsum ⊢
      rw [hx, hsum]
      omega

/-- **Tightness.** If `2^w ≤ n · 255`, two different `n`-byte strings have a
zero sum token, so the backward channel would report equality. -/
theorem sumToken_collision (w n : Nat) (hn : 2 ^ w ≤ n * 255) :
    ∃ as bs : List Byte, as.length = n ∧ bs.length = n ∧ as ≠ bs ∧ sumToken w as bs = 0 := by
  obtain ⟨as, hlen, hsum⟩ := exists_bytes_with_sum n (2 ^ w) hn
  refine ⟨as, zeros n, hlen, by simp [zeros], ?_, ?_⟩
  · intro h
    have h0 := (natSum_eq_zero_iff as (zeros n) (by simp [zeros, hlen])).mpr h
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [sumToken_toNat, hsum]
    simp

/-- **Exact condition.** The sum token is a sound equality test on all
`n`-byte inputs iff `n · 255 < 2^w`. -/
theorem sumToken_sound_iff (w n : Nat) :
    (∀ as bs : List Byte, as.length = n → bs.length = n → sumToken w as bs = 0 → as = bs)
      ↔ n * 255 < 2 ^ w := by
  constructor
  · intro hsound
    apply Nat.lt_of_not_le
    intro hle
    obtain ⟨as, bs, ha, hb, hne, hz⟩ := sumToken_collision w n hle
    exact hne (hsound as bs ha hb hz)
  · intro hlt as bs ha hb hz
    exact (sumToken_eq_zero_iff w as bs (by rw [ha, hb]) (by rw [ha]; exact hlt)).mp hz

/-- With a 32-bit accumulator the backward channel is sound for every evidence
length up to 16,843,009 bytes, and not beyond. -/
theorem sumToken32_max_length : 16843009 * 255 < 2 ^ 32 ∧ ¬ (16843010 * 255 < 2 ^ 32) := by
  decide

/-- With an 8-bit accumulator two bytes already suffice for a false "equal":
`1 + 255 ≡ 0 (mod 256)`. -/
example : sumToken 8 [1, 255] [0, 0] = 0 := by decide

end MLDSA44FaultLimits.Accumulators
