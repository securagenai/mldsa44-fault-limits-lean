/-
The evaluated W5 hardened release: `W5_hardened` and `publish_masked` in
`src/w5h/w6.c` (lines 532–578), shown simplified as Fig. 2 of the ESL letter:

  t1 = ev_token_fwd(&ev);  t2 = ev_token_bwd(&ev);
  if ((t1 | t2) != 0) goto done;                // early branch kept
  m1 = ok_mask(t1); m2 = ok_mask(t2);
  for (i = 0; i < 2420; i++) B[i] = (uint8_t)(cand[i] & m1 & m2);
  m = m1 & m2;  *L = (2420 & m) | (99 & ~m);    // in publish_masked
  rc = (int)((m1 & m2 & 1) - 1);                // in W5_hardened

Tokens and masks are 32-bit words; `cand[i]` is a byte promoted to 32 bits
and the store truncates back to a byte. `done:` returns `rc = −1` and leaves
`B` and `L` untouched (the harness pre-sets `L = 99`).

Faults are overrides of one named value or step (a list of length ≤ 1 is
the single-fault model): the early branch, `t1`, `t2`, `m1`, `m2`, the AND
with `m1` or with `m2` for one byte of the copy, the combined mask `m` used
for `L`, and — as a boundary case — a data fault that replaces the shared
56-byte evidence record `ev`.

Results
* `fig2_correct`: equal evidence, no fault ⇒ `B = cand`, `L = 2420`, `rc = 0`.
* `fig2_single_fault_safe`: faulty evidence and any single fault other than
  an evidence-record fault ⇒ `B` untouched or all-zero, `rc = −1`, and `L`
  untouched or `99` — the outcome observed for the eighteen skipped or
  flipped early branches of the sweep. (The two inspection skips that wrote
  non-candidate data to `B` lie outside this model, which starts after
  `inspect`.)
* `fig2_evidence_fault_releases`, `fig2_only_evidence_fault_releases`: the
  only modelled single fault that publishes the candidate is a data fault
  making the evidence record equal its expected value (both tokens read it) —
  the letter's stated limitation.
* `fig2_two_faults_release`: two token faults release; the bound is exact.
* `fig2_acc_single_fault_safe`: the same with the letter's tokens (OR of byte
  XORs forward, sum of byte XORs backward, 32-bit) on the 56-byte record.

Hypotheses: tokens zero only on equality and `ok_mask t = 0xFFFFFFFF` for
`t = 0` **and `0` otherwise** (`ExactMask32`). Both are discharged for the
evaluated code in `EvaluatedCode`. `fig2_only_evidence_fault_releases` also
needs a candidate with a non-zero byte and a forward token that is zero only
on equality for the overwriting record. The iteration-count parts of the
tokens are not needed for these results.
-/
import MLDSA44FaultLimits.Basic
import MLDSA44FaultLimits.Accumulators

namespace MLDSA44FaultLimits.ReleaseFig2

open MLDSA44FaultLimits

abbrev W := BitVec 32

/-- What the observer and the caller see: `B` and `L` (`none` = never
written during the call) and the returned status. -/
structure Obs (N : Nat) where
  buf : Option (Buf N)
  len : Option W
  rc  : W

/-- The status returned at `done:` (−1). -/
def rcFail : W := BitVec.allOnes 32

structure Impl where
  tokFwd : List Byte → List Byte → W
  tokBwd : List Byte → List Byte → W
  okMask : W → W

inductive Fault (N : Nat) where
  | gate (v : Bool)        -- early branch skipped/flipped: `true` continues to the copy
  | t1 (v : W)
  | t2 (v : W)
  | m1 (v : W)
  | m2 (v : W)
  | and1 (i : Fin N)       -- byte `i` copied without `& m1`
  | and2 (i : Fin N)       -- byte `i` copied without `& m2`
  | m (v : W)              -- the combined mask used for `L` (`rc` uses `m1 &&& m2`)
  | ev (v : List Byte)     -- data fault on the shared evidence record

namespace Fault
variable {N : Nat}
def gate? : Fault N → Option Bool | .gate v => some v | _ => none
def t1? : Fault N → Option W | .t1 v => some v | _ => none
def t2? : Fault N → Option W | .t2 v => some v | _ => none
def m1? : Fault N → Option W | .m1 v => some v | _ => none
def m2? : Fault N → Option W | .m2 v => some v | _ => none
def m? : Fault N → Option W | .m v => some v | _ => none
def ev? : Fault N → Option (List Byte) | .ev v => some v | _ => none
def skips1 (i : Fin N) : Fault N → Bool | .and1 j => decide (j = i) | _ => false
def skips2 (i : Fin N) : Fault N → Bool | .and2 j => decide (j = i) | _ => false
/-- Every fault except a data fault on the evidence record. -/
def inDecision : Fault N → Prop | .ev _ => False | _ => True
end Fault

/-- One call of the Fig. 2 release under the overrides `fs`. -/
def run {N : Nat} (impl : Impl) (ev₀ exp : List Byte) (cand : Buf N)
    (fs : List (Fault N)) : Obs N :=
  let ev := (fs.findSome? Fault.ev?).getD ev₀
  let t1 := (fs.findSome? Fault.t1?).getD (impl.tokFwd ev exp)
  let t2 := (fs.findSome? Fault.t2?).getD (impl.tokBwd ev exp)
  let pass := (fs.findSome? Fault.gate?).getD (decide ((t1 ||| t2) = 0))
  if pass then
    let m1 := (fs.findSome? Fault.m1?).getD (impl.okMask t1)
    let m2 := (fs.findSome? Fault.m2?).getD (impl.okMask t2)
    let m := (fs.findSome? Fault.m?).getD (m1 &&& m2)
    { buf := some (fun i =>
        let a : W := if fs.any (Fault.skips1 i) then (cand i).setWidth 32
                     else (cand i).setWidth 32 &&& m1
        let b : W := if fs.any (Fault.skips2 i) then a else a &&& m2
        b.setWidth 8)
      len := some ((2420#32 &&& m) ||| (99#32 &&& ~~~m))
      rc := (m1 &&& m2 &&& 1#32) - 1#32 }
  else { buf := none, len := none, rc := rcFail }

/-- `ok_mask` returns all-ones for a zero token and zero otherwise. -/
def ExactMask32 (okMask : W → W) : Prop :=
  ∀ t, okMask t = if t = 0 then BitVec.allOnes 32 else 0

/-! ### Helper facts about the arithmetic of Fig. 2 -/

theorem byte_roundtrip (x : Byte) : (x.setWidth 32).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp

@[simp] theorem and_ff8 (x : Byte) : x &&& 255#8 = x := by
  have h : (255#8 : Byte) = BitVec.allOnes 8 := by decide
  rw [h, BitVec.and_allOnes]

@[simp] theorem not_allOnes32 : ~~~(BitVec.allOnes 32) = 0#32 := by decide

theorem rcFail_eq : (0#32 - 1#32 : W) = rcFail := by decide

theorem len_zero_mask : ((2420#32 &&& 0#32) ||| (99#32 &&& ~~~0#32)) = 99#32 := by decide
theorem rc_zero_mask : ((0#32 &&& 1#32) - 1#32) = rcFail := by decide
theorem len_full_mask :
    ((2420#32 &&& BitVec.allOnes 32) ||| (99#32 &&& ~~~(BitVec.allOnes 32))) = 2420#32 := by
  decide
theorem rc_full_mask : ((BitVec.allOnes 32 &&& 1#32) - 1#32) = 0#32 := by decide

theorem or_ne_zero_right {x y : W} (hy : y ≠ 0) : (x ||| y) ≠ 0 := by
  intro h; exact hy (BitVec.or_eq_zero_iff.mp h).2

theorem or_ne_zero_left {x y : W} (hx : x ≠ 0) : (x ||| y) ≠ 0 := by
  intro h; exact hx (BitVec.or_eq_zero_iff.mp h).1

/-! ### Correctness -/

theorem fig2_correct {N : Nat} (impl : Impl) (exp : List Byte) (cand : Buf N)
    (h1 : impl.tokFwd exp exp = 0) (h2 : impl.tokBwd exp exp = 0)
    (hmask : ExactMask32 impl.okMask) :
    run impl exp exp cand [] = { buf := some cand, len := some 2420#32, rc := 0#32 } := by
  have hm0 : impl.okMask 0 = BitVec.allOnes 32 := by rw [hmask, if_pos rfl]
  simp only [BitVec.ofNat_eq_ofNat] at h1 h2 hm0
  simp [run, h1, h2, hm0]

/-! ### Single-fault safety -/

/-- **Single-fault safety of Fig. 2.** With faulty evidence, every single fault
in the decision (early branch, either token, either mask, the combined mask,
one AND of the copy) leaves `B` untouched or all-zero, returns −1, and leaves
`L` untouched or sets it to 99. -/
theorem fig2_single_fault_safe {N : Nat} (impl : Impl) (ev₀ exp : List Byte) (cand : Buf N)
    (hne : ev₀ ≠ exp)
    (hsound1 : impl.tokFwd ev₀ exp = 0 → ev₀ = exp)
    (hsound2 : impl.tokBwd ev₀ exp = 0 → ev₀ = exp)
    (hmask : ExactMask32 impl.okMask)
    (fs : List (Fault N)) (hfs : fs.length ≤ 1) (hin : ∀ f ∈ fs, f.inDecision) :
    (∀ b, (run impl ev₀ exp cand fs).buf = some b → ∀ i, b i = 0) ∧
    (run impl ev₀ exp cand fs).rc = rcFail ∧
    ((run impl ev₀ exp cand fs).len = none ∨ (run impl ev₀ exp cand fs).len = some 99#32) := by
  have ht1 : impl.tokFwd ev₀ exp ≠ 0 := fun h => hne (hsound1 h)
  have ht2 : impl.tokBwd ev₀ exp ≠ 0 := fun h => hne (hsound2 h)
  have hm1 : impl.okMask (impl.tokFwd ev₀ exp) = 0 := by rw [hmask, if_neg ht1]
  have hm2 : impl.okMask (impl.tokBwd ev₀ exp) = 0 := by rw [hmask, if_neg ht2]
  have hor : (impl.tokFwd ev₀ exp ||| impl.tokBwd ev₀ exp) ≠ 0 := or_ne_zero_left ht1
  have hor1 : ∀ v : W, (v ||| impl.tokBwd ev₀ exp) ≠ 0 := fun v => or_ne_zero_right ht2
  have hor2 : ∀ v : W, (impl.tokFwd ev₀ exp ||| v) ≠ 0 := fun v => or_ne_zero_left ht1
  clear hsound1 hsound2 hne
  simp only [ne_eq, BitVec.ofNat_eq_ofNat] at ht1 ht2 hm1 hm2 hor hor1 hor2
  match fs, hfs, hin with
  | [], _, _ =>
      simp [run, hor, rcFail]
  | [f], _, hin =>
      cases f with
      | gate v =>
          cases v
          · simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, rcFail]
          · refine ⟨?_, ?_, ?_⟩
            · intro b hb i
              simp only [run, List.findSome?_cons, List.findSome?_nil, Fault.gate?, Fault.ev?,
                Fault.t1?, Fault.t2?, Fault.m1?, Fault.m2?, Fault.m?, Option.getD_some,
                Option.getD_none, ite_true, Option.some.injEq] at hb
              subst hb
              simp [Fault.skips1, Fault.skips2, hm1, hm2]
            · simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, Fault.m1?, Fault.m2?,
                Fault.m?, hm1, hm2, rcFail]
            · right
              simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, Fault.m1?, Fault.m2?,
                Fault.m?, hm1, hm2]
      | t1 v =>
          simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor1, rcFail]
      | t2 v =>
          simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor2, rcFail]
      | m1 v => simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor, rcFail]
      | m2 v => simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor, rcFail]
      | and1 j => simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor, rcFail]
      | and2 j => simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor, rcFail]
      | m v => simp [run, Fault.gate?, Fault.ev?, Fault.t1?, Fault.t2?, hor, rcFail]
      | ev v => exact absurd (hin _ (List.mem_singleton_self _)) (by simp [Fault.inDecision])

/-! ### Boundary of the guarantee -/

/-- **Shared evidence record.** One data fault that makes the evidence record
equal its expected value releases the complete candidate with `L = 2420` and
status 0, since both tokens read that record. -/
theorem fig2_evidence_fault_releases {N : Nat} (impl : Impl) (ev₀ exp : List Byte)
    (cand : Buf N) (h1 : impl.tokFwd exp exp = 0) (h2 : impl.tokBwd exp exp = 0)
    (hmask : ExactMask32 impl.okMask) :
    run impl ev₀ exp cand [.ev exp] = { buf := some cand, len := some 2420#32, rc := 0#32 } := by
  have hm0 : impl.okMask 0 = BitVec.allOnes 32 := by rw [hmask, if_pos rfl]
  simp only [BitVec.ofNat_eq_ofNat] at h1 h2 hm0
  simp [run, Fault.ev?, Fault.t1?, Fault.t2?, Fault.gate?, Fault.m1?, Fault.m2?, Fault.m?,
    Fault.skips1, Fault.skips2, h1, h2, hm0]

/-- An evidence-record fault that does not produce the expected value is as
harmless as any other single fault. -/
theorem fig2_evidence_fault_safe {N : Nat} (impl : Impl) (ev₀ exp v : List Byte)
    (cand : Buf N) (hv : v ≠ exp)
    (hsound1 : impl.tokFwd v exp = 0 → v = exp) :
    run impl ev₀ exp cand [.ev v] = { buf := none, len := none, rc := rcFail } := by
  have ht1 : impl.tokFwd v exp ≠ 0 := fun h => hv (hsound1 h)
  have hor : (impl.tokFwd v exp ||| impl.tokBwd v exp) ≠ 0 := or_ne_zero_left ht1
  simp only [ne_eq, BitVec.ofNat_eq_ofNat] at hor
  simp [run, Fault.ev?, Fault.t1?, Fault.t2?, Fault.gate?, hor]

/-- **The only single fault that publishes the candidate.** If the candidate
has a non-zero byte and the tokens are sound for every record, a single fault
publishes the candidate only if it overwrites the evidence record with its
expected value. -/
theorem fig2_only_evidence_fault_releases {N : Nat} (impl : Impl) (ev₀ exp : List Byte)
    (cand : Buf N) (hne : ev₀ ≠ exp) (hnz : ∃ i, cand i ≠ 0)
    (hsound1 : impl.tokFwd ev₀ exp = 0 → ev₀ = exp)
    (hsound2 : impl.tokBwd ev₀ exp = 0 → ev₀ = exp)
    (hmask : ExactMask32 impl.okMask) (f : Fault N)
    (hsoundEv : ∀ v, f = .ev v → impl.tokFwd v exp = 0 → v = exp)
    (hrel : (run impl ev₀ exp cand [f]).buf = some cand) : f = .ev exp := by
  obtain ⟨i, hi⟩ := hnz
  cases f with
  | ev v =>
      by_cases hv : v = exp
      · rw [hv]
      · rw [fig2_evidence_fault_safe impl ev₀ exp v cand hv (hsoundEv v rfl)] at hrel
        simp at hrel
  | _ =>
      have hsafe := (fig2_single_fault_safe impl ev₀ exp cand hne hsound1 hsound2
        hmask [_] (by simp) (by simp [Fault.inDecision])).1 cand hrel i
      exact absurd hsafe hi

/-- **Two faults suffice.** Forcing both tokens to zero releases the complete
candidate with `L = 2420` and status 0, whatever the evidence. -/
theorem fig2_two_faults_release {N : Nat} (impl : Impl) (ev₀ exp : List Byte) (cand : Buf N)
    (hmask : ExactMask32 impl.okMask) :
    run impl ev₀ exp cand [.t1 0, .t2 0] = { buf := some cand, len := some 2420#32, rc := 0#32 } := by
  have hm0 : impl.okMask 0 = BitVec.allOnes 32 := by rw [hmask, if_pos rfl]
  simp only [BitVec.ofNat_eq_ofNat] at hm0
  simp [run, List.findSome?_cons, List.any_cons, Fault.ev?, Fault.t1?, Fault.t2?, Fault.gate?,
    Fault.m1?, Fault.m2?, Fault.m?, Fault.skips1, Fault.skips2, hm0]

/-! ### With the letter's tokens on the 56-byte evidence record -/

open Accumulators in
/-- `tok_fwd`: OR of byte XORs; `tok_bwd`: sum of byte XORs taken in reverse
order; both 32-bit. -/
def accImpl (okMask : W → W) : Impl :=
  { tokFwd := fun ev exp => orToken 32 ev exp
    tokBwd := fun ev exp => sumToken 32 ev.reverse exp.reverse
    okMask := okMask }

open Accumulators in
theorem fig2_acc_single_fault_safe {N : Nat} (okMask : W → W) (hmask : ExactMask32 okMask)
    (ev₀ exp : List Byte) (hlen₀ : ev₀.length = 56) (hlen : exp.length = 56) (hne : ev₀ ≠ exp)
    (cand : Buf N) (fs : List (Fault N)) (hfs : fs.length ≤ 1)
    (hin : ∀ f ∈ fs, f.inDecision) :
    (∀ b, (run (accImpl okMask) ev₀ exp cand fs).buf = some b → ∀ i, b i = 0) ∧
    (run (accImpl okMask) ev₀ exp cand fs).rc = rcFail ∧
    ((run (accImpl okMask) ev₀ exp cand fs).len = none ∨
      (run (accImpl okMask) ev₀ exp cand fs).len = some 99#32) := by
  apply fig2_single_fault_safe (accImpl okMask) ev₀ exp cand hne _ _ hmask fs hfs hin
  · intro h
    exact (orToken_eq_zero_iff 32 (by decide) ev₀ exp (by rw [hlen₀, hlen])).mp h
  · intro h
    have hr := (sumToken_eq_zero_iff 32 ev₀.reverse exp.reverse (by simp [hlen₀, hlen])
      (by simp [hlen₀])).mp h
    exact List.reverse_inj.mp hr

end MLDSA44FaultLimits.ReleaseFig2
