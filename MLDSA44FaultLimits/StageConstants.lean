/-
The evidence stage constants of `src/w5h/w6.c` (lines 35–41) and the claims
of the paper (§4, "Key transcripts"): the three stage constants have Hamming
weight 32, the step words have weights between 28 and 36, any two constants
differ in at least 21 bits, and each stage constant is the XOR of its four row
step words.

The constants are the 64-bit values of the C source, written as natural
numbers below 2^64 (`all_lt`); XOR and population count are computed on
naturals, which coincide with the 64-bit operations on such values.

`inspect` (lines 260, 265, 290) builds each stage word by XOR-ing the step
word of every row that passes. `stage_eq_iff_*` shows that the stage word
equals its constant exactly when all four rows pass; `stage_partial_far` that
otherwise it differs from the constant in at least 26 bits, so no single-bit
change of a stage word turns a failing record into the expected one.

All statements are closed computations checked by the kernel
(`decide +kernel`); they use only `propext`.
-/
namespace MLDSA44FaultLimits.StageConstants

def magicVer : Nat := 0xf1d651357ca41374
def magicBnd : Nat := 0x927e32487996eea1
def magicMsk : Nat := 0xc5af2e5d7064234d

def stepsVer : List Nat :=
  [0x597fc35a76748c61, 0xda90be8ea94af0b2, 0x4f77738998d1c7c8, 0x3d4e5f683b4ba86f]
def stepsBnd : List Nat :=
  [0x255649642c34b64f, 0x4be0ce899acd9151, 0x438858f8e403d36c, 0xbf40ed5d2b6c1ad3]
def stepsMsk : List Nat :=
  [0xcd022ae430f4a4b3, 0x5683799fd10bb45b, 0x49d4dea1be7ea16c, 0x17faa3872fe592c9]

/-- The fifteen constants: three stage constants, then the twelve step words. -/
def allConsts : List Nat := [magicVer, magicBnd, magicMsk] ++ stepsVer ++ stepsBnd ++ stepsMsk

/-- Population count of a 64-bit value, computed with fuel. -/
def popAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => x % 2 + popAux k (x / 2)

def pop (x : Nat) : Nat := popAux 64 x

/-- Hamming distance. -/
def dist (x y : Nat) : Nat := pop (x ^^^ y)

/-- Stage word after the row loop: each passing row contributes its step. -/
def stage (steps : List Nat) (ok : List Bool) : Nat :=
  (List.zipWith (fun s b => if b then s else 0) steps ok).foldl (· ^^^ ·) 0

theorem all_lt : ∀ c ∈ allConsts, c < 2 ^ 64 := by decide +kernel

theorem magic_eq_xor_steps :
    stage stepsVer [true, true, true, true] = magicVer ∧
    stage stepsBnd [true, true, true, true] = magicBnd ∧
    stage stepsMsk [true, true, true, true] = magicMsk := by decide +kernel

theorem magic_weights : pop magicVer = 32 ∧ pop magicBnd = 32 ∧ pop magicMsk = 32 := by
  decide +kernel

theorem step_weights : ∀ s ∈ stepsVer ++ stepsBnd ++ stepsMsk, 28 ≤ pop s ∧ pop s ≤ 36 := by
  decide +kernel

/-- Any two of the fifteen constants differ in at least 21 bits. -/
theorem min_distance :
    ∀ i < 15, ∀ j < 15, i ≠ j → 21 ≤ dist (allConsts.getD i 0) (allConsts.getD j 0) := by
  decide +kernel

/-- The bound 21 is attained (second bounds step vs third mask step). -/
theorem min_distance_attained : dist (stepsBnd.getD 1 0) (stepsMsk.getD 2 0) = 21 := by
  decide +kernel

theorem stage_eq_iff_ver : ∀ b₀ b₁ b₂ b₃ : Bool,
    stage stepsVer [b₀, b₁, b₂, b₃] = magicVer ↔ (b₀ && b₁ && b₂ && b₃) = true := by
  decide +kernel
theorem stage_eq_iff_bnd : ∀ b₀ b₁ b₂ b₃ : Bool,
    stage stepsBnd [b₀, b₁, b₂, b₃] = magicBnd ↔ (b₀ && b₁ && b₂ && b₃) = true := by
  decide +kernel
theorem stage_eq_iff_msk : ∀ b₀ b₁ b₂ b₃ : Bool,
    stage stepsMsk [b₀, b₁, b₂, b₃] = magicMsk ↔ (b₀ && b₁ && b₂ && b₃) = true := by
  decide +kernel

/-- If any row fails, the stage word is at least 26 bits from its constant
(28 for verification, 27 for bounds, 26 for the mask stage). -/
theorem stage_partial_far : ∀ b₀ b₁ b₂ b₃ : Bool, (b₀ && b₁ && b₂ && b₃) = false →
    28 ≤ dist (stage stepsVer [b₀, b₁, b₂, b₃]) magicVer ∧
    27 ≤ dist (stage stepsBnd [b₀, b₁, b₂, b₃]) magicBnd ∧
    26 ≤ dist (stage stepsMsk [b₀, b₁, b₂, b₃]) magicMsk := by
  decide +kernel

end MLDSA44FaultLimits.StageConstants
