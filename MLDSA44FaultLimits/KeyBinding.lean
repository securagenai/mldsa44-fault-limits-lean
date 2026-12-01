/-
Key-bound masked publication (paper §4, "Key transcripts" and Algorithm 1).

Model
* `F : List Byte → κ` is the release KDF; the paper's
  `F(b,E,c̃) = SHAKE256(MLDSA44_RELEASE ∥ b ∥ E ∥ c̃, 32)`.
  SHAKE256 is *not* modelled: `F` is an arbitrary function, and the only
  property used is an explicit no-collision hypothesis on the two inputs.
* `S : κ → Buf N` is the masking-stream expansion (`N = 2420` in the paper).
* `D` is the domain literal, `b` the 32-byte base secret, `E` the 56-byte
  evidence string `LE64(V) ∥ LE64(N) ∥ LE64(M) ∥ 0²⁵⁶`, and `c` the 32-byte
  challenge seed.

Results
* `kdfInput_injective`: fixed-length fields make the KDF input injective in
  `(b, E, c)`. This is proved, not assumed.
* `key_binding`: if the observed evidence or the verifier's challenge differs,
  the outgoing key differs, assuming no KDF collision on that pair.
* `release_correct`, `bypass_publishes`, `bypass_scrambled`: what the final XOR
  publishes. The paper's sentence "bypassing the final comparison alone then
  XORs a different stream into B and does not restore the original" needs a
  second hypothesis, `S k_in ≠ S k_out` (distinct streams), in addition to the
  KDF hypothesis.
* `public_key_decodes`: if a fault makes the incoming key equal to a public
  value (zero key after a skipped `derive`, keyless stream after a skipped
  absorb), anyone can decode the whole buffer. This is the "value computed
  once" failure of W6d/W6e (§7, §8).
* `double_absorb_cancels`: the W6e mechanism — two absorbs of the same key at
  the same sponge position (skipped position update) cancel, leaving the state
  of a zero-key absorb.
-/
import MLDSA44FaultLimits.Basic

namespace MLDSA44FaultLimits.KeyBinding

open MLDSA44FaultLimits

/-- The KDF input `D ∥ b ∥ E ∥ c` with fixed field lengths 32, 56, 32. -/
def kdfInput (D : List Byte) (b : Buf 32) (E : Buf 56) (c : Buf 32) : List Byte :=
  D ++ List.ofFn b ++ List.ofFn E ++ List.ofFn c

/-- Fixed-length fields: equal KDF inputs have equal `(b, E, c)`. -/
theorem kdfInput_injective {D : List Byte} {b b' : Buf 32} {E E' : Buf 56} {c c' : Buf 32}
    (h : kdfInput D b E c = kdfInput D b' E' c') : b = b' ∧ E = E' ∧ c = c' := by
  unfold kdfInput at h
  -- peel the last field `c`
  have h1 := List.append_inj h (by simp)
  have hc : c = c' := list_ofFn_injective h1.2
  -- peel `E`
  have h2 := List.append_inj h1.1 (by simp)
  have hE : E = E' := list_ofFn_injective h2.2
  -- peel `b` (the prefix `D` is common)
  have h3 := List.append_inj h2.1 rfl
  have hb : b = b' := list_ofFn_injective h3.2
  exact ⟨hb, hE, hc⟩

/-- If the evidence or the challenge differs, the two KDF inputs differ. -/
theorem kdfInput_ne {D : List Byte} {b : Buf 32} {Estar Eobs : Buf 56} {csig cver : Buf 32}
    (hdiff : Eobs ≠ Estar ∨ cver ≠ csig) :
    kdfInput D b Eobs cver ≠ kdfInput D b Estar csig := by
  intro h
  have := kdfInput_injective h
  rcases hdiff with hE | hc
  · exact hE this.2.1
  · exact hc this.2.2

/-- **Key binding (§4).** A mismatch in the evidence or in the verifier's
reconstructed challenge changes the outgoing key, provided the KDF has no
collision on these two inputs (explicit hypothesis `hF`). -/
theorem key_binding {κ : Type} (F : List Byte → κ) (D : List Byte) (b : Buf 32)
    (Estar Eobs : Buf 56) (csig cver : Buf 32)
    (hdiff : Eobs ≠ Estar ∨ cver ≠ csig)
    (hF : kdfInput D b Eobs cver ≠ kdfInput D b Estar csig →
          F (kdfInput D b Eobs cver) ≠ F (kdfInput D b Estar csig)) :
    F (kdfInput D b Eobs cver) ≠ F (kdfInput D b Estar csig) :=
  hF (kdfInput_ne hdiff)

/-- Masked candidate written to `B` before verification: `C ⊕ S(k_in)`. -/
def masked {κ : Type} {N : Nat} (S : κ → Buf N) (kin : κ) (C : Buf N) : Buf N :=
  Buf.xor C (S kin)

/-- Final in-place XOR with `S(k_out)`. -/
def release {κ : Type} {N : Nat} (S : κ → Buf N) (kout : κ) (B : Buf N) : Buf N :=
  Buf.xor B (S kout)

/-- Matching keys expose the accepted encoding. -/
theorem release_correct {κ : Type} {N : Nat} (S : κ → Buf N) (k : κ) (C : Buf N) :
    release S k (masked S k C) = C := by
  unfold release masked; exact Buf.xor_xor_cancel C (S k)

/-- Bypassing the comparison publishes `C ⊕ (S k_in ⊕ S k_out)`. -/
theorem bypass_publishes {κ : Type} {N : Nat} (S : κ → Buf N) (kin kout : κ) (C : Buf N) :
    release S kout (masked S kin C) = Buf.xor C (Buf.xor (S kin) (S kout)) := by
  unfold release masked; exact Buf.xor_assoc C (S kin) (S kout)

/-- The published buffer equals the candidate exactly when the two streams agree. -/
theorem bypass_restores_iff {κ : Type} {N : Nat} (S : κ → Buf N) (kin kout : κ) (C : Buf N) :
    release S kout (masked S kin C) = C ↔ S kin = S kout := by
  rw [bypass_publishes]
  constructor
  · intro h
    have hz : Buf.xor (S kin) (S kout) = Buf.zero := by
      have h' := congrArg (Buf.xor C) h
      rw [← Buf.xor_assoc, Buf.xor_self, Buf.zero_xor] at h'
      exact h'
    exact (Buf.xor_eq_zero_iff _ _).mp hz
  · intro h; rw [h, Buf.xor_self, Buf.xor_zero]

/-- **Bypass scrambles (§4).** With distinct streams for the two keys, bypassing
the final comparison does not restore the candidate. -/
theorem bypass_scrambled {κ : Type} {N : Nat} (S : κ → Buf N) (kin kout : κ) (C : Buf N)
    (hS : S kin ≠ S kout) : release S kout (masked S kin C) ≠ C :=
  fun h => hS ((bypass_restores_iff S kin kout C).mp h)

/-- **End-to-end form.** Evidence or challenge mismatch + no KDF collision +
distinct streams ⇒ bypassing the comparison does not publish the candidate. -/
theorem mismatch_bypass_scrambled {κ : Type} {N : Nat} (F : List Byte → κ) (S : κ → Buf N)
    (D : List Byte) (b : Buf 32) (Estar Eobs : Buf 56) (csig cver : Buf 32) (C : Buf N)
    (hdiff : Eobs ≠ Estar ∨ cver ≠ csig)
    (hF : kdfInput D b Eobs cver ≠ kdfInput D b Estar csig →
          F (kdfInput D b Eobs cver) ≠ F (kdfInput D b Estar csig))
    (hS : ∀ k₁ k₂ : κ, k₁ ≠ k₂ → S k₁ ≠ S k₂) :
    release S (F (kdfInput D b Eobs cver)) (masked S (F (kdfInput D b Estar csig)) C) ≠ C := by
  apply bypass_scrambled
  intro h
  exact hS _ _ (key_binding F D b Estar Eobs csig cver hdiff hF) h.symm

/-- **Public key ⇒ public decoding (§7, §8).** If a single fault leaves the
incoming key equal to a public value `k₀`, anyone who computes `S k₀` recovers
the complete candidate from `B`. -/
theorem public_key_decodes {κ : Type} {N : Nat} (S : κ → Buf N) (k₀ : κ) (C : Buf N) :
    Buf.xor (masked S k₀ C) (S k₀) = C :=
  release_correct S k₀ C

/-! ### Sponge position and the W6e self-cancellation -/

/-- XOR a 32-byte block into the rate portion `st` (of `r` bytes) at byte
offset `p`. Positions outside `[p, p+32)` are unchanged. -/
def absorbAt {r : Nat} (st : Buf r) (p : Nat) (x : Buf 32) : Buf r := fun i =>
  if h : p ≤ i.val ∧ i.val < p + 32 then st i ^^^ x ⟨i.val - p, by omega⟩ else st i

/-- Absorbing the zero block changes nothing. -/
theorem absorbAt_zero {r : Nat} (st : Buf r) (p : Nat) : absorbAt st p Buf.zero = st := by
  funext i
  unfold absorbAt
  split <;> simp [BitVec.xor_zero]

/-- **W6e self-cancellation (§8).** Two absorbs of the same key at the same
position — the position update between them skipped — give the state of a
single zero-key absorb (`k ⊕ k = 0`). -/
theorem double_absorb_cancels {r : Nat} (st : Buf r) (p : Nat) (key : Buf 32) :
    absorbAt (absorbAt st p key) p key = absorbAt st p Buf.zero := by
  rw [absorbAt_zero]
  funext i
  unfold absorbAt
  split
  · simp [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · rfl

end MLDSA44FaultLimits.KeyBinding
