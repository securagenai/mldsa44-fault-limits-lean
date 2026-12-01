/-
Key-recovery algebra (paper §6, F2a/F2b and F2c-prime).

Signing gives `z_j = y_j + c·s_{1,j}` for every response row `j` in the ring
`R_q = ℤ_q[X]/(X²⁵⁶+1)`. The statements below hold in any commutative ring
`R` (Lean core class `Lean.Grind.CommRing`); invertibility of `c − c'` or `c`
is an explicit hypothesis. The NTT, `SampleInBall`, the coefficient bound
`[−2, 2]` and the public `t₁` check used by the solver are not modelled.

* `differential_relation`: an unaffected row satisfies
  `z_j − z'_j = (c − c')·s_{1,j}` (F2a, partial nonce reuse).
* `recover_row`: if `c − c'` is a unit, that row of `s₁` is determined.
* `recover_from_known_mask`: a known mask gives `s₁ = (z − y)/c` (F2c-prime).
* `one_row_fault_recovers_three` / `distinct_rows_recover_all`: a fault in one
  row leaves three rows (768 of 1,024 coefficients); two faults in distinct
  rows together give all four rows.
-/
import MLDSA44FaultLimits.Params

namespace MLDSA44FaultLimits.KeyRecovery

section Ring

variable {R : Type} [Lean.Grind.CommRing R]

/-- Same mask, two challenges: the difference of responses isolates `s`. -/
theorem differential_relation (y c c' s : R) :
    (y + c * s) - (y + c' * s) = (c - c') * s := by
  grind

/-- If `u` inverts `c − c'`, the row is recovered as `u·(z − z')`. -/
theorem recover_row (y c c' s u : R) (hu : u * (c - c') = 1) :
    s = u * ((y + c * s) - (y + c' * s)) := by
  grind

/-- A predictable mask `y` and an invertible challenge give `s = c⁻¹(z − y)`. -/
theorem recover_from_known_mask (y c s u : R) (hu : u * c = 1) :
    s = u * ((y + c * s) - y) := by
  grind

/-- Row-wise form of F2a. Rows are indexed by `Fin 4`. A mask fault changes
only row `r` (`y' j = y j` for `j ≠ r`). With `u·(c − c') = 1`, every other
row of `s₁` equals `u·(z_j − z'_j)`. -/
theorem recover_unaffected_rows (y y' s z z' : Fin 4 → R) (c c' u : R) (r : Fin 4)
    (hz : ∀ j, z j = y j + c * s j) (hz' : ∀ j, z' j = y' j + c' * s j)
    (hy : ∀ j, j ≠ r → y' j = y j) (hu : u * (c - c') = 1) :
    ∀ j, j ≠ r → s j = u * (z j - z' j) := by
  intro j hj
  rw [hz j, hz' j, hy j hj]
  exact recover_row (y j) c c' (s j) u hu

/-- Two faulty signatures whose faults hit distinct rows `r₁ ≠ r₂`, each paired
with the clean same-coins reference: every row of `s₁` is recovered by one of
the two pairs. -/
theorem distinct_rows_recover_all (y y₁ y₂ s z z₁ z₂ : Fin 4 → R) (c c₁ c₂ u₁ u₂ : R)
    (r₁ r₂ : Fin 4) (hr : r₁ ≠ r₂)
    (hz : ∀ j, z j = y j + c * s j)
    (hz₁ : ∀ j, z₁ j = y₁ j + c₁ * s j) (hz₂ : ∀ j, z₂ j = y₂ j + c₂ * s j)
    (hy₁ : ∀ j, j ≠ r₁ → y₁ j = y j) (hy₂ : ∀ j, j ≠ r₂ → y₂ j = y j)
    (hu₁ : u₁ * (c - c₁) = 1) (hu₂ : u₂ * (c - c₂) = 1) :
    ∀ j, s j = u₁ * (z j - z₁ j) ∨ s j = u₂ * (z j - z₂ j) := by
  intro j
  by_cases h : j = r₁
  · subst h
    exact Or.inr (recover_unaffected_rows y y₂ s z z₂ c c₂ u₂ r₂ hz hz₂ hy₂ hu₂ j hr)
  · exact Or.inl (recover_unaffected_rows y y₁ s z z₁ c c₁ u₁ r₁ hz hz₁ hy₁ hu₁ j h)

end Ring

/-! ### Counting coefficients (ℓ = 4 rows of n = 256 coefficients) -/

/-- Rows untouched by a fault in row `r`. -/
def unaffectedRows (r : Fin 4) : List (Fin 4) := (List.finRange 4).filter (· ≠ r)

/-- One faulted row leaves three rows: 768 of the 1,024 coefficients of `s₁`. -/
theorem one_row_fault_recovers_three :
    ∀ r : Fin 4, (unaffectedRows r).length = 3 ∧
      (unaffectedRows r).length * MLDSA44.n = 768 := by
  decide

/-- Faults in two distinct rows: the union of the unaffected rows is every row. -/
theorem distinct_rows_cover :
    ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → ∀ j : Fin 4, j ∈ unaffectedRows r₁ ∨ j ∈ unaffectedRows r₂ := by
  decide

end MLDSA44FaultLimits.KeyRecovery
