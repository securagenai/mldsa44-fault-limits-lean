/-
The functions of the evaluated W5 hardened code, `src/w5h/w6.c`
(SHA-256 2929056e…56ee):

  ev_token_fwd (l. 501–511): acc |= a[i]^b[i] over the 56 evidence bytes,
                             cnt++; return acc | (cnt ^ 56)        (uint32_t)
  ev_token_bwd (l. 513–524): the same in reverse order with acc += …   (uint32_t)
  ok_mask      (l. 526–530): nonzero = (t | (0u - t)) >> 31; return nonzero - 1u
  W5_hardened  (l. 548–578): volatile uint32_t t1 = t2 = UINT32_MAX; …

This module discharges the two hypotheses of `ReleaseFig2` for that code:
* `okMaskC_exact`: `ok_mask` returns 0xFFFFFFFF for a zero token and 0
  otherwise, for all 2^32 inputs (kernel proof, no native evaluation);
* `tokFwdC_sound`, `tokBwdC_sound`: on two 56-byte records both tokens are
  zero only on equality (the 32-bit sum cannot wrap: 56 · 255 < 2^32);
* `withCount_short`: a loop that ran other than 56 times yields a non-zero
  token whatever the accumulator holds (the iteration-count check).
Of the resulting theorems about `codeImpl`, `code_single_fault_safe` assumes
two different 56-byte records and at most one fault in the decision;
`code_only_evidence_fault_releases` assumes two different 56-byte records, a
candidate with a non-zero byte and an evidence overwrite that keeps the record
at 56 bytes; the others assume nothing.
-/
import MLDSA44FaultLimits.ReleaseFig2
import MLDSA44FaultLimits.Accumulators

namespace MLDSA44FaultLimits.EvaluatedCode

open MLDSA44FaultLimits Accumulators ReleaseFig2

/-- `ok_mask` as written in C, on 32-bit words. -/
def okMaskC (t : W) : W := ((t ||| (0 - t)) >>> 31) - 1

/-- **`ok_mask` is exact.** All-ones for a zero token, zero otherwise. -/
theorem okMaskC_exact : ExactMask32 okMaskC := by
  intro t
  by_cases ht : t = 0
  · subst ht; decide
  · rw [if_neg ht]
    have hlt : t.toNat < 2 ^ 32 := t.isLt
    have hpos : t.toNat ≠ 0 := by
      intro h; exact ht (BitVec.eq_of_toNat_eq (by simpa using h))
    have p32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    have p31 : (2 : Nat) ^ 31 = 2147483648 := by decide
    have hsh : (t ||| (0 - t)) >>> 31 = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
      have hz : (0 : BitVec 32).toNat = 0 := rfl
      rw [hz, Nat.add_zero]
      have hneg : (2 ^ 32 - t.toNat) % 2 ^ 32 = 2 ^ 32 - t.toNat := by
        rw [p32] at hlt ⊢; omega
      rw [hneg]
      have h1 : t.toNat ≤ t.toNat ||| (2 ^ 32 - t.toNat) := Nat.left_le_or
      have h2 : 2 ^ 32 - t.toNat ≤ t.toNat ||| (2 ^ 32 - t.toNat) := Nat.right_le_or
      have h3 : t.toNat ||| (2 ^ 32 - t.toNat) < 2 ^ 32 :=
        Nat.or_lt_two_pow hlt (by rw [p32] at hlt ⊢; omega)
      have h1n : (1#32).toNat = 1 := rfl
      rw [h1n, p31]
      rw [p32] at h1 h2 h3 hlt ⊢
      omega
    unfold okMaskC
    rw [hsh]
    decide

/-- The iteration-count check of both tokens: `acc | (cnt ^ 56)`. -/
def withCount (acc : W) (cnt : Nat) : W := acc ||| (BitVec.ofNat 32 cnt ^^^ 56#32)

theorem withCount_full (acc : W) : withCount acc 56 = acc := by
  unfold withCount
  rw [BitVec.xor_self]
  simp

/-- A loop that ran `cnt ≠ 56` times gives a non-zero token, whatever the
accumulator holds. -/
theorem withCount_short (acc : W) (cnt : Nat) (hlt : cnt < 2 ^ 32) (hne : cnt ≠ 56) :
    withCount acc cnt ≠ 0 := by
  unfold withCount
  apply or_ne_zero_right
  intro hx
  have heq := BitVec.xor_eq_zero_iff.mp hx
  have h2 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h2
  exact hne (by simpa using h2)

/-- `ev_token_fwd` and `ev_token_bwd` after a completed loop over the record. -/
def tokFwdC (ev exp : List Byte) : W := withCount (orToken 32 ev exp) 56
def tokBwdC (ev exp : List Byte) : W := withCount (sumToken 32 ev.reverse exp.reverse) 56

/-- The evaluated decision: the code's tokens and `ok_mask`. -/
def codeImpl : Impl := { tokFwd := tokFwdC, tokBwd := tokBwdC, okMask := okMaskC }

theorem tokFwdC_sound (ev exp : List Byte) (h₁ : ev.length = 56) (h₂ : exp.length = 56) :
    tokFwdC ev exp = 0 → ev = exp := by
  intro h
  rw [tokFwdC, withCount_full] at h
  exact (orToken_eq_zero_iff 32 (by decide) ev exp (by rw [h₁, h₂])).mp h

theorem tokBwdC_sound (ev exp : List Byte) (h₁ : ev.length = 56) (h₂ : exp.length = 56) :
    tokBwdC ev exp = 0 → ev = exp := by
  intro h
  rw [tokBwdC, withCount_full] at h
  have hr := (sumToken_eq_zero_iff 32 ev.reverse exp.reverse (by simp [h₁, h₂])
    (by simp [h₁])).mp h
  exact List.reverse_inj.mp hr

theorem tokFwdC_self (exp : List Byte) : tokFwdC exp exp = 0 := by
  rw [tokFwdC, withCount_full, orToken_self]

theorem tokBwdC_self (exp : List Byte) : tokBwdC exp exp = 0 := by
  rw [tokBwdC, withCount_full, sumToken_self]

/-! ### The evaluated code -/

theorem code_correct {N : Nat} (exp : List Byte) (cand : Buf N) :
    run codeImpl exp exp cand [] = { buf := some cand, len := some 2420#32, rc := 0#32 } :=
  fig2_correct codeImpl exp cand (tokFwdC_self exp) (tokBwdC_self exp) okMaskC_exact

/-- **Single-fault safety of the evaluated release.** For any two different
56-byte evidence records and any single fault in the decision, `B` stays
untouched or all-zero, the status is −1, and `L` stays untouched or is set
to 99. -/
theorem code_single_fault_safe {N : Nat} (ev₀ exp : List Byte) (h₀ : ev₀.length = 56)
    (h : exp.length = 56) (hne : ev₀ ≠ exp) (cand : Buf N)
    (fs : List (Fault N)) (hfs : fs.length ≤ 1) (hin : ∀ f ∈ fs, f.inDecision) :
    (∀ b, (run codeImpl ev₀ exp cand fs).buf = some b → ∀ i, b i = 0) ∧
    (run codeImpl ev₀ exp cand fs).rc = rcFail ∧
    ((run codeImpl ev₀ exp cand fs).len = none ∨
      (run codeImpl ev₀ exp cand fs).len = some 99#32) :=
  fig2_single_fault_safe codeImpl ev₀ exp cand hne (tokFwdC_sound ev₀ exp h₀ h)
    (tokBwdC_sound ev₀ exp h₀ h) okMaskC_exact fs hfs hin

/-- **The only single fault that publishes the candidate** in the evaluated
release overwrites the 56-byte evidence record with its expected value. The
candidate has a non-zero byte (an all-zero candidate equals the zeroed
output), and an overwrite keeps the record at 56 bytes, as the C array does. -/
theorem code_only_evidence_fault_releases {N : Nat} (ev₀ exp : List Byte)
    (h₀ : ev₀.length = 56) (h : exp.length = 56) (hne : ev₀ ≠ exp) (cand : Buf N)
    (hnz : ∃ i, cand i ≠ 0) (f : Fault N) (hf : ∀ v, f = .ev v → v.length = 56)
    (hrel : (run codeImpl ev₀ exp cand [f]).buf = some cand) : f = .ev exp :=
  fig2_only_evidence_fault_releases codeImpl ev₀ exp cand hne hnz
    (tokFwdC_sound ev₀ exp h₀ h) (tokBwdC_sound ev₀ exp h₀ h) okMaskC_exact f
    (fun v hv => tokFwdC_sound v exp (hf v hv) h) hrel

theorem code_evidence_fault_releases {N : Nat} (ev₀ exp : List Byte) (cand : Buf N) :
    run codeImpl ev₀ exp cand [.ev exp] = { buf := some cand, len := some 2420#32, rc := 0#32 } :=
  fig2_evidence_fault_releases codeImpl ev₀ exp cand (tokFwdC_self exp) (tokBwdC_self exp)
    okMaskC_exact

theorem code_two_faults_release {N : Nat} (ev₀ exp : List Byte) (cand : Buf N) :
    run codeImpl ev₀ exp cand [.t1 0, .t2 0] =
      { buf := some cand, len := some 2420#32, rc := 0#32 } :=
  fig2_two_faults_release codeImpl ev₀ exp cand okMaskC_exact

end MLDSA44FaultLimits.EvaluatedCode
