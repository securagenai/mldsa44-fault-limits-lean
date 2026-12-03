/-
The release decision as a single point of failure (paper §9).

Two abstract models of private staging with a faulty candidate `c` already
staged (the "second event" setting of §9). Faults are given as a list of
overrides; a list of length ≤ 1 is the paper's single-fault model.

* **W5 checked.** One comparison result `r` decides a plain copy; status and
  length are constants. One override of `r` releases the complete candidate
  with success status (`w5Checked_one_fault_releases`).
* **W5 hardened.** Two independent tokens `t₁` (forward) and `t₂` (backward),
  two masks `m₁ = mask t₁`, `m₂ = mask t₂`, copy `B[i] = c[i] ∧ m₁ ∧ m₂`,
  success derived from the masks. The early rejection branch is kept;
  `Impl.pre` selects whether it reads `t₁` or a separate comparison. When the
  evidence differs from its expected value (`ev ≠ exp`), a single override of
  the early branch, of either token, of either mask, or of one AND in the copy
  loop leaves `B` all-zero and never reports success
  (`w5Hardened_one_fault_safe`), in both early-branch variants. With a shared
  early branch two overrides release (`w5Hardened_two_faults_release`), so
  the single-fault bound is exact; with a separate one, three overrides
  release (`w5Hardened_three_faults_release`), and whether two can is not
  checked.

Hypotheses of the safety theorem, all explicit, besides `ev ≠ exp` and at
most one override:
1. each token is zero only on equality for the evidence pair at hand
   (proved for the OR and sum tokens in `Accumulators`, with `n·255 < 2^w`
   for the sum);
2. `mask t` is all-ones for `t = 0` **and zero otherwise**. The weaker wording
   "all-ones only for a zero token" does not suffice:
   `weak_mask_spec_insufficient` gives a single-fault partial leak;
3. a separate early comparison (`Impl.pre = some p`), if used, accepts only
   equal records.
The iteration-count checks of the two comparisons are not needed for the
single-fault result (a fault may set either token to any value).

These are model-level statements; they do not replace the binary-level sweeps.
-/
import MLDSA44FaultLimits.Basic
import MLDSA44FaultLimits.Accumulators

namespace MLDSA44FaultLimits.ReleaseDecision

open MLDSA44FaultLimits

/-- What one call leaves behind: whether `B` was written, its content (all
zero if untouched), and whether the call reported success (status 0 and
`L = 2420`). -/
structure Outcome (N : Nat) where
  wrote   : Bool
  buf     : Buf N
  success : Bool

/-- The untouched result of an ordinary rejection. -/
def rejected {N : Nat} : Outcome N := ⟨false, Buf.zero, false⟩

/-! ### W5 checked -/

/-- The single decision value of W5 checked can be overridden. -/
inductive CheckedFault where
  | decision (v : Bool)

def CheckedFault.decision? : CheckedFault → Option Bool
  | .decision v => some v

/-- W5 checked: one comparison, one branch, plain copy, constant status. -/
def w5Checked {N : Nat} (cmp : List Byte → List Byte → Bool) (ev exp : List Byte) (c : Buf N)
    (fs : List CheckedFault) : Outcome N :=
  let r := (fs.findSome? CheckedFault.decision?).getD (cmp ev exp)
  if r then ⟨true, c, true⟩ else rejected

theorem w5Checked_correct {N : Nat} (cmp : List Byte → List Byte → Bool) (exp : List Byte)
    (c : Buf N) (hcmp : cmp exp exp = true) : w5Checked cmp exp exp c [] = ⟨true, c, true⟩ := by
  simp [w5Checked, hcmp]

theorem w5Checked_rejects {N : Nat} (cmp : List Byte → List Byte → Bool) (ev exp : List Byte)
    (c : Buf N) (hcmp : cmp ev exp = false) : w5Checked cmp ev exp c [] = rejected := by
  simp [w5Checked, hcmp]

/-- **Single point of failure (W5 checked).** Whatever the comparator and the
evidence, one fault on the decision releases the complete candidate with
success status, exactly as a successful call. -/
theorem w5Checked_one_fault_releases {N : Nat} (cmp : List Byte → List Byte → Bool)
    (ev exp : List Byte) (c : Buf N) :
    w5Checked cmp ev exp c [.decision true] = ⟨true, c, true⟩ := by
  simp [w5Checked, CheckedFault.decision?]

/-! ### W5 hardened -/

/-- Single-site faults of the hardened decision. -/
inductive Fault (N : Nat) where
  | early (v : Bool)          -- early rejection branch skipped or flipped
  | token1 (v : BitVec 32)    -- any corruption of the forward comparison
  | token2 (v : BitVec 32)    -- any corruption of the backward comparison
  | mask1 (v : Byte)          -- any corruption of the first mask derivation
  | mask2 (v : Byte)          -- any corruption of the second mask derivation
  | skipAnd1 (i : Fin N)      -- byte `i` copied without the AND with `m₁`
  | skipAnd2 (i : Fin N)      -- byte `i` copied without the AND with `m₂`

namespace Fault
variable {N : Nat}
def early? : Fault N → Option Bool | .early v => some v | _ => none
def token1? : Fault N → Option (BitVec 32) | .token1 v => some v | _ => none
def token2? : Fault N → Option (BitVec 32) | .token2 v => some v | _ => none
def mask1? : Fault N → Option Byte | .mask1 v => some v | _ => none
def mask2? : Fault N → Option Byte | .mask2 v => some v | _ => none
def skips1 (i : Fin N) : Fault N → Bool | .skipAnd1 j => decide (j = i) | _ => false
def skips2 (i : Fin N) : Fault N → Bool | .skipAnd2 j => decide (j = i) | _ => false
end Fault

/-- The two comparisons, the mask derivation and the early-branch comparison
of an implementation. `pre = none`: the early branch reads `t₁` (shared,
worst case); `pre = some p`: it uses a separate comparison `p` (as in W5
checked, whose early branch is kept). -/
structure Impl where
  tok1 : List Byte → List Byte → BitVec 32
  tok2 : List Byte → List Byte → BitVec 32
  mask : BitVec 32 → Byte
  pre  : Option (List Byte → List Byte → Bool) := none

/-- W5 hardened under the list `fs` of overrides. -/
def w5Hardened {N : Nat} (impl : Impl) (ev exp : List Byte) (c : Buf N)
    (fs : List (Fault N)) : Outcome N :=
  let t1 := (fs.findSome? Fault.token1?).getD (impl.tok1 ev exp)
  let t2 := (fs.findSome? Fault.token2?).getD (impl.tok2 ev exp)
  let honestPass := match impl.pre with
    | none => decide (t1 = 0)
    | some p => p ev exp
  let pass := (fs.findSome? Fault.early?).getD honestPass
  let m1 := (fs.findSome? Fault.mask1?).getD (impl.mask t1)
  let m2 := (fs.findSome? Fault.mask2?).getD (impl.mask t2)
  if pass then
    { wrote := true
      buf := fun i =>
        let a := if fs.any (Fault.skips1 i) then c i else c i &&& m1
        if fs.any (Fault.skips2 i) then a else a &&& m2
      success := decide ((m1 &&& m2) = BitVec.allOnes 8) }
  else rejected

/-- `0xFF` is the all-ones byte (simp normal form of `BitVec.allOnes 8`). -/
@[simp] theorem and_ff (x : Byte) : x &&& 255#8 = x := by
  have h : (255#8 : Byte) = BitVec.allOnes 8 := by decide
  rw [h, BitVec.and_allOnes]

/-- The mask specification needed by the safety theorem. -/
def ExactMask (mask : BitVec 32 → Byte) : Prop :=
  ∀ t, mask t = if t = 0 then BitVec.allOnes 8 else 0

theorem w5Hardened_correct {N : Nat} (impl : Impl) (exp : List Byte) (c : Buf N)
    (h1 : impl.tok1 exp exp = 0) (h2 : impl.tok2 exp exp = 0) (hmask : ExactMask impl.mask)
    (hpre : ∀ p, impl.pre = some p → p exp exp = true) :
    w5Hardened impl exp exp c [] = ⟨true, c, true⟩ := by
  have hm0 : impl.mask 0 = BitVec.allOnes 8 := by rw [hmask, if_pos rfl]
  simp only [BitVec.ofNat_eq_ofNat] at h1 h2 hm0
  cases hp : impl.pre with
  | none => simp [w5Hardened, hp, h1, h2, hm0]
  | some p => simp [w5Hardened, hp, h1, h2, hm0, hpre p hp]

/-- Helper: with an exact mask, a non-zero token gives the zero mask. -/
theorem mask_of_ne {mask : BitVec 32 → Byte} (hmask : ExactMask mask) {t : BitVec 32}
    (ht : t ≠ 0) : mask t = 0 := by
  rw [hmask, if_neg ht]

theorem allOnes_ne_zero8 : BitVec.allOnes 8 ≠ (0 : Byte) := by decide

/-- **Single-fault safety (W5 hardened).** With a faulty candidate (evidence
differs), any single fault from the model leaves `B` all-zero — so no
position of `B` holds a non-zero candidate byte — and never reports success. -/
theorem w5Hardened_one_fault_safe {N : Nat} (impl : Impl) (ev exp : List Byte) (c : Buf N)
    (hne : ev ≠ exp)
    (hsound1 : impl.tok1 ev exp = 0 → ev = exp)
    (hsound2 : impl.tok2 ev exp = 0 → ev = exp)
    (hmask : ExactMask impl.mask)
    (hpre : ∀ p, impl.pre = some p → p ev exp = true → ev = exp)
    (fs : List (Fault N)) (hfs : fs.length ≤ 1) :
    (w5Hardened impl ev exp c fs).success = false ∧
      ∀ i, (w5Hardened impl ev exp c fs).buf i = 0 := by
  cases hp : impl.pre with
  | some p =>
    have hp0 : p ev exp = false := by
      cases h : p ev exp with
      | false => rfl
      | true => exact absurd (hpre p hp h) hne
    have ht1 : impl.tok1 ev exp ≠ 0 := fun h => hne (hsound1 h)
    have ht2 : impl.tok2 ev exp ≠ 0 := fun h => hne (hsound2 h)
    have hm1 : impl.mask (impl.tok1 ev exp) = 0 := mask_of_ne hmask ht1
    have hm2 : impl.mask (impl.tok2 ev exp) = 0 := mask_of_ne hmask ht2
    clear hsound1 hsound2 hne hpre
    simp only [ne_eq, BitVec.ofNat_eq_ofNat] at ht1 ht2 hm1 hm2
    match fs, hfs with
    | [], _ => simp [w5Hardened, hp, hp0, rejected]
    | [f], _ =>
        cases f with
        | early v =>
            cases v
            · simp [w5Hardened, hp, Fault.early?, rejected]
            · simp [w5Hardened, hp, Fault.early?, Fault.token1?, Fault.token2?, Fault.mask1?,
                Fault.mask2?, Fault.skips1, Fault.skips2, hm1, hm2]
        | token1 v => simp [w5Hardened, hp, hp0, Fault.early?, rejected]
        | token2 v => simp [w5Hardened, hp, hp0, Fault.early?, rejected]
        | mask1 v => simp [w5Hardened, hp, hp0, Fault.early?, rejected]
        | mask2 v => simp [w5Hardened, hp, hp0, Fault.early?, rejected]
        | skipAnd1 j => simp [w5Hardened, hp, hp0, Fault.early?, rejected]
        | skipAnd2 j => simp [w5Hardened, hp, hp0, Fault.early?, rejected]
  | none =>
  have ht1 : impl.tok1 ev exp ≠ 0 := fun h => hne (hsound1 h)
  have ht2 : impl.tok2 ev exp ≠ 0 := fun h => hne (hsound2 h)
  have hm1 : impl.mask (impl.tok1 ev exp) = 0 := mask_of_ne hmask ht1
  have hm2 : impl.mask (impl.tok2 ev exp) = 0 := mask_of_ne hmask ht2
  have hm0 : impl.mask 0 = BitVec.allOnes 8 := by rw [hmask, if_pos rfl]
  clear hsound1 hsound2 hne hpre
  simp only [ne_eq, BitVec.ofNat_eq_ofNat] at ht1 ht2 hm1 hm2 hm0
  match fs, hfs with
  | [], _ =>
      simp [w5Hardened, hp, ht1, rejected]
  | [f], _ =>
      cases f with
      | early v =>
          cases v
          · simp [w5Hardened, hp, Fault.early?, rejected]
          · simp [w5Hardened, hp, Fault.early?, Fault.token1?, Fault.token2?, Fault.mask1?,
              Fault.mask2?, Fault.skips1, Fault.skips2, hm1, hm2]
      | token1 v =>
          by_cases hv : v = 0
          · subst hv
            simp [w5Hardened, hp, Fault.early?, Fault.token1?, Fault.token2?, Fault.mask1?,
              Fault.mask2?, Fault.skips1, Fault.skips2, hm2]
          · simp only [BitVec.ofNat_eq_ofNat] at hv
            simp [w5Hardened, hp, Fault.early?, Fault.token1?, hv, rejected]
      | token2 v =>
          simp [w5Hardened, hp, Fault.early?, Fault.token1?, ht1, rejected]
      | mask1 v =>
          simp [w5Hardened, hp, Fault.early?, Fault.token1?, ht1, rejected]
      | mask2 v =>
          simp [w5Hardened, hp, Fault.early?, Fault.token1?, ht1, rejected]
      | skipAnd1 j =>
          simp [w5Hardened, hp, Fault.early?, Fault.token1?, ht1, rejected]
      | skipAnd2 j =>
          simp [w5Hardened, hp, Fault.early?, Fault.token1?, ht1, rejected]

/-- **The bound is exact (shared early branch).** Two faults — both tokens
forced to zero — release the complete candidate with success status, whatever
the evidence. -/
theorem w5Hardened_two_faults_release {N : Nat} (impl : Impl) (ev exp : List Byte) (c : Buf N)
    (hmask : ExactMask impl.mask) (hp : impl.pre = none) :
    w5Hardened impl ev exp c [.token1 0, .token2 0] = ⟨true, c, true⟩ := by
  have hm0 : impl.mask 0 = BitVec.allOnes 8 := by rw [hmask, if_pos rfl]
  simp only [BitVec.ofNat_eq_ofNat] at hm0
  simp [w5Hardened, hp, List.findSome?_cons, List.any_cons, Fault.early?, Fault.token1?,
    Fault.token2?, Fault.mask1?, Fault.mask2?, Fault.skips1, Fault.skips2, hm0]

/-- With a separate early comparison, three faults (early branch and both
tokens) release the complete candidate with success status. -/
theorem w5Hardened_three_faults_release {N : Nat} (impl : Impl) (ev exp : List Byte)
    (c : Buf N) (hmask : ExactMask impl.mask) :
    w5Hardened impl ev exp c [.early true, .token1 0, .token2 0] = ⟨true, c, true⟩ := by
  have hm0 : impl.mask 0 = BitVec.allOnes 8 := by rw [hmask, if_pos rfl]
  simp only [BitVec.ofNat_eq_ofNat] at hm0
  simp [w5Hardened, List.findSome?_cons, List.any_cons, Fault.early?, Fault.token1?,
    Fault.token2?, Fault.mask1?, Fault.mask2?, Fault.skips1, Fault.skips2, hm0]

/-- **The mask must be zero for non-zero tokens.** A mask that is all-ones
*only* for a zero token but `0xFE` otherwise satisfies the weaker wording,
yet one fault (forward token forced to zero) copies `c[i] ∧ 0xFE`, which
equals every even candidate byte. -/
theorem weak_mask_spec_insufficient :
    ∃ (impl : Impl) (ev exp : List Byte) (c : Buf 1),
      (∀ t, impl.mask t = BitVec.allOnes 8 ↔ t = 0) ∧
      (impl.tok1 ev exp = 0 → ev = exp) ∧ (impl.tok2 ev exp = 0 → ev = exp) ∧
      ev ≠ exp ∧
      (w5Hardened impl ev exp c [.token1 0]).wrote = true ∧
      (w5Hardened impl ev exp c [.token1 0]).buf 0 = c 0 ∧ c 0 ≠ 0 := by
  refine ⟨{ tok1 := fun x y => if x = y then 0 else 1,
            tok2 := fun x y => if x = y then 0 else 1,
            mask := fun t => if t = 0 then BitVec.allOnes 8 else 0xFE },
          [1], [0], fun _ => 0x02, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, iff_false]
      decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### Instantiation with the accumulators of §9 -/

open Accumulators in
/-- The paper's tokens: forward OR and backward sum of XOR differences, both
in 32-bit words. -/
def accImpl (mask : BitVec 32 → Byte) (pre : Option (List Byte → List Byte → Bool) := none) :
    Impl :=
  { tok1 := orToken 32, tok2 := sumToken 32, mask := mask, pre := pre }

open Accumulators in
/-- **Corollary.** For evidence strings of equal length `n` with
`n · 255 < 2^32` and an exact mask, the hardened decision built from the OR and
sum tokens is single-fault safe. -/
theorem accImpl_one_fault_safe {N : Nat} (mask : BitVec 32 → Byte) (hmask : ExactMask mask)
    (pre : Option (List Byte → List Byte → Bool))
    (ev exp : List Byte) (hlen : ev.length = exp.length) (hn : ev.length * 255 < 2 ^ 32)
    (hne : ev ≠ exp) (hpre : ∀ p, pre = some p → p ev exp = true → ev = exp)
    (c : Buf N) (fs : List (Fault N)) (hfs : fs.length ≤ 1) :
    (w5Hardened (accImpl mask pre) ev exp c fs).success = false ∧
      ∀ i, (w5Hardened (accImpl mask pre) ev exp c fs).buf i = 0 :=
  w5Hardened_one_fault_safe (accImpl mask pre) ev exp c hne
    (fun h => (orToken_eq_zero_iff 32 (by decide) ev exp hlen).mp h)
    (fun h => (sumToken_eq_zero_iff 32 ev exp hlen hn).mp h)
    hmask hpre fs hfs

end MLDSA44FaultLimits.ReleaseDecision
