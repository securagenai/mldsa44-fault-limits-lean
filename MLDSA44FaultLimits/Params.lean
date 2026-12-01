/-
ML-DSA-44 parameters (FIPS 204, Tables 1 and 2) and the encoding sizes the
paper relies on: the 2,420-byte signature, 1,024 secret coefficients of s₁,
20,480 packed-key bits, and 768 = 3 · 256 coefficients from three rows.

Every statement here is closed arithmetic, checked by `decide`.
-/
namespace MLDSA44FaultLimits.MLDSA44

/-- Bit length of a natural number (`bitlen 0 = 0`), computed with fuel so that
the kernel can evaluate it. The fuel 64 suffices for all values used here. -/
def bitlenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else 1 + bitlenAux fuel (x / 2)

def bitlen (x : Nat) : Nat := bitlenAux 64 x

def q : Nat := 8380417
def n : Nat := 256
def k : Nat := 4
def l : Nat := 4
def eta : Nat := 2
def tau : Nat := 39
def beta : Nat := tau * eta
def gamma1 : Nat := 2 ^ 17
def gamma2 : Nat := (q - 1) / 88
def omega : Nat := 80
def lambda : Nat := 128
def d : Nat := 13

/-- Signature length (FIPS 204, `sigEncode`): `λ/4 + ℓ·32·(1 + bitlen(γ₁−1)) + ω + k`. -/
def sigBytes : Nat := lambda / 4 + l * 32 * (1 + bitlen (gamma1 - 1)) + omega + k

/-- Public-key length: `32 + 32·k·(bitlen(q−1) − d)`. -/
def pkBytes : Nat := 32 + 32 * k * (bitlen (q - 1) - d)

/-- Secret-key length: `128 + 32·((ℓ+k)·bitlen(2η) + d·k)`. -/
def skBytes : Nat := 32 + 32 + 64 + 32 * ((l + k) * bitlen (2 * eta) + d * k)

/-- Bytes of the challenge seed `c̃` (λ/4). -/
def ctildeBytes : Nat := lambda / 4

/-- Bytes of one packed response row `z_j`. -/
def zRowBytes : Nat := 32 * (1 + bitlen (gamma1 - 1))

theorem beta_eq : beta = 78 := by decide
theorem gamma1_eq : gamma1 = 131072 := by decide
theorem bitlen_gamma1_sub_one : bitlen (gamma1 - 1) = 17 := by decide
theorem bitlen_q_sub_one : bitlen (q - 1) = 23 := by decide
theorem bitlen_two_eta : bitlen (2 * eta) = 3 := by decide

/-- The 2,420-byte signature: 32 bytes of `c̃`, four 576-byte rows of `z`, 84 hint bytes. -/
theorem sigBytes_eq : sigBytes = 2420 := by decide
theorem sigBytes_split : sigBytes = ctildeBytes + l * zRowBytes + (omega + k) ∧
    ctildeBytes = 32 ∧ zRowBytes = 576 ∧ omega + k = 84 := by decide

theorem pkBytes_eq : pkBytes = 1312 := by decide
theorem skBytes_eq : skBytes = 2560 := by decide

/-- "one of all 20,480 packed-key bits" (pre-call population). -/
theorem packed_key_bits : skBytes * 8 = 20480 := by decide

/-- `s₁` has ℓ · n = 1,024 coefficients; three rows give 768. -/
theorem s1_coefficients : l * n = 1024 := by decide
theorem three_rows : (l - 1) * n = 768 := by decide

/-- Rejection bound on `‖z‖∞`: `γ₁ − β = 130,994`. -/
theorem z_bound : gamma1 - beta = 130994 := by decide

end MLDSA44FaultLimits.MLDSA44
