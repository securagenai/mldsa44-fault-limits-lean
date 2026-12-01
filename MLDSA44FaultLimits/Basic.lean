/-
Basic definitions shared by all modules.

* `Byte` is an 8-bit bit vector.
* `Buf N` is an `N`-byte buffer, modelled as a function `Fin N → Byte`.
* `Buf.xor` is bytewise XOR; `Buf.zero` is the all-zero buffer.

Only Lean core is used (no Mathlib).
-/
namespace MLDSA44FaultLimits

/-- One byte. -/
abbrev Byte := BitVec 8

/-- An `N`-byte buffer. -/
abbrev Buf (N : Nat) := Fin N → Byte

namespace Buf

variable {N : Nat}

/-- Bytewise XOR of two buffers. -/
def xor (a b : Buf N) : Buf N := fun i => a i ^^^ b i

/-- The all-zero buffer. -/
def zero : Buf N := fun _ => 0

@[simp] theorem xor_apply (a b : Buf N) (i : Fin N) : xor a b i = a i ^^^ b i := rfl

@[simp] theorem zero_apply (i : Fin N) : (zero : Buf N) i = 0 := rfl

theorem xor_self (a : Buf N) : xor a a = zero := by
  funext i; simp [BitVec.xor_self]

theorem xor_zero (a : Buf N) : xor a zero = a := by
  funext i; simp [BitVec.xor_zero]

theorem zero_xor (a : Buf N) : xor zero a = a := by
  funext i; simp [BitVec.zero_xor]

theorem xor_assoc (a b c : Buf N) : xor (xor a b) c = xor a (xor b c) := by
  funext i; simp [BitVec.xor_assoc]

theorem xor_comm (a b : Buf N) : xor a b = xor b a := by
  funext i; simp [BitVec.xor_comm]

/-- XOR with `b` twice is the identity. -/
theorem xor_xor_cancel (a b : Buf N) : xor (xor a b) b = a := by
  rw [xor_assoc, xor_self, xor_zero]

/-- `a ⊕ b = 0` exactly when `a = b`. -/
theorem xor_eq_zero_iff (a b : Buf N) : xor a b = zero ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [xor_apply, zero_apply] at hi
    exact BitVec.xor_eq_zero_iff.mp hi
  · intro h; subst h; exact xor_self a

end Buf

/-- `List.ofFn` is injective (helper; not provided by core under this name). -/
theorem list_ofFn_injective {α : Type} {n : Nat} {f g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have hf : (List.ofFn f)[i.val]'(by simp) = f i := by simp
  have hg : (List.ofFn g)[i.val]'(by simp) = g i := by simp
  rw [← hf, ← hg]
  simp [h]

end MLDSA44FaultLimits
