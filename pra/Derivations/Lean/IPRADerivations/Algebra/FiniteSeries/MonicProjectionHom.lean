import IPRADerivations.Algebra.FiniteSeries.MonicUnitProjection

/-! # Extending a product projection to a coefficient homomorphism

The coordinate representation and the power basis supply the zero,
unit and addition laws. It remains to justify multiplication in
the particular representation of the monic product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients

variable [Coefficients] [MonicCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem projection_of_mul (p Q D I R S s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (mul : Γ ⊢[PRAAx] Fm.all (Fm.all (homMul projectBody (Syn.shift (Syn.shift Q))
      (Syn.shift (Syn.shift D)) (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
      (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) (Syn.shift (Syn.shift zero))
      (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift (pairT p I))) (var 1) (var 0)))) :
    Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I) := by
  refine .andI ?_ (.andI ?_ (.andI (project_additive p Q D I (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hQ) hd hD) mul))
  · rw [coordinate_zero, coordinate_zero]
    exact (project_body _ _ _).eqTrans (FiniteAlgebra.project_zero _ _ _ _ hD)
  · exact (project_body _ _ _).eqTrans (project_unit _ _ _ _ _ _ _ hp hQ hi hD hR)

#print axioms projection_of_mul

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
