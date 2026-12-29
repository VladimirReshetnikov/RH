import IPRADerivations.Foundations.FamilyPlacesAndQuadraticDomainBudgets

/-! # Cross-field normalized product, finite-part row, and cyclic logarithm budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`, strictly
`[propext, Quot.sound]`) for cross-multiplied product ratios, cyclic and
power-majorant logarithm bounds, and weighted finite-part row shifts:
- `mul_le_of_prod_ratio_le_and_cross_le`
- `zle_cyclic_cap_of_le`
- `zle_cyclic_power_of_le`
- `zle_power_majorant_of_le`
- `zle_finiteRow_upper_of_change`
- `zle_finiteRow_lower_of_change` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.NormalizedProductAndCyclicLogBudgets

open_ipra
open _root_.LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cross-multiply a product-denominator ratio bound `(U_R * U_p) / (V_R * V_p)` to `U_t / V_t`. -/
theorem mul_le_of_prod_ratio_le_and_cross_le (a U_R V_R U_p V_p U_t V_t d : PTm n)
    (hVR : Γ ⊢[PRAAx] le one V_R) (hVp : Γ ⊢[PRAAx] le one V_p)
    (h1 : Γ ⊢[PRAAx] le (a * (V_R * V_p)) ((U_R * U_p) * d))
    (hcross : Γ ⊢[PRAAx] le ((U_R * U_p) * V_t) (U_t * (V_R * V_p))) :
    Γ ⊢[PRAAx] le (a * V_t) (U_t * d) :=
  mul_le_of_ratio_le_and_cross_le a (U_R * U_p) (V_R * V_p) U_t V_t d
    (Common.one_le_mul V_R V_p hVR hVp) h1 hcross

/-- Transitivity for cyclic difference logarithm caps. -/
theorem zle_cyclic_cap_of_le (f : PTm n) (x a B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle x (ZT.ofNat two * a + ZT.ofNat (two * f)))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat two * a + ZT.ofNat (two * f)) B) :
    Γ ⊢[PRAAx] zle x B := by
  ipra_zle zsl h1 + zsl h2

/-- Transitivity for cyclic power logarithm caps. -/
theorem zle_cyclic_power_of_le (k f D : PTm n) (x a B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle x (ZT.ofNat k * a + ZT.ofNat (two * f * D)))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat k * a + ZT.ofNat (two * f * D)) B) :
    Γ ⊢[PRAAx] zle x B := by
  ipra_zle zsl h1 + zsl h2

/-- Transitivity for power-majorant logarithm caps. -/
theorem zle_power_majorant_of_le (k : PTm n) (x a b B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle x (ZT.ofNat k * (a + b)))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat k * (a + b)) B) :
    Γ ⊢[PRAAx] zle x B := by
  ipra_zle zsl h1 + zsl h2

/-- Upper bound on a weighted finite-part row from the old row and its adjustment. -/
theorem zle_finiteRow_upper_of_change (W : PTm n) (old next chg A C : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat W * (next - old)) (ZT.ofNat W * (chg + ZT.ofNat two)))
    (hold : Γ ⊢[PRAAx] zle (ZT.ofNat W * old) A)
    (hchg : Γ ⊢[PRAAx] zle (ZT.ofNat W * chg) C) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * next) (A + C + ZT.ofNat (two * W)) := by
  ipra_zle zsl h + zsl hold + zsl hchg

/-- Upper bound on a weighted original row recovered from the finite-part row and its adjustment. -/
theorem zle_finiteRow_lower_of_change (W : PTm n) (old next chg B C : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat W * (chg - ZT.ofNat (num 4))) (ZT.ofNat W * (next - old)))
    (hnext : Γ ⊢[PRAAx] zle (ZT.ofNat W * next) B)
    (hchg : Γ ⊢[PRAAx] zle C (ZT.ofNat W * chg)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * old) (B - C + ZT.ofNat (num 4 * W)) := by
  ipra_zle zsl h + zsl hnext + zsl hchg

#print axioms mul_le_of_prod_ratio_le_and_cross_le
#print axioms zle_cyclic_cap_of_le
#print axioms zle_cyclic_power_of_le
#print axioms zle_power_majorant_of_le
#print axioms zle_finiteRow_upper_of_change
#print axioms zle_finiteRow_lower_of_change

end LeanProofs.IPRA.Foundations.NormalizedProductAndCyclicLogBudgets
