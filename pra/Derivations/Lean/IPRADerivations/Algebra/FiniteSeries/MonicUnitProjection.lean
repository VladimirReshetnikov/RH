import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Projecting the unit and sums of a monic coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_basis project_zero project_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_additive (p Q D I : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (homAdd projectBody (Syn.shift (Syn.shift Q))
      (Syn.shift (Syn.shift D)) (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I))
      (Syn.shift (Syn.shift (pairT p I))) (var 1) (var 0))) := by
  ipra_enter with [hp,hQ,hd,hD] using [subst_homAdd,dvd]
  unfold homAdd
  refine (project_body _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_congr _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)
  rw [coordinate_add, coordinate_add]
  exact project_sum _ _ _ _ _ _ hp hQ hd hD

variable [MonicCoefficients]

theorem project_unit (p Q D I R S s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffUnit Q D R S) ≐
      coeffUnit p I zero s := by
  have hz := pw_one_le (le_trans Common.one_le_two hp) I
  have old := unit_basis Q D R S hQ (le_trans hi hD) hR
  refine Prf.eqTrans ?_ (unit_basis p I zero s hp hi hz).eqSymm
  have eq := scalar_right_congr p I one old
  rw [coordinate_scale, coordinate_scale] at eq
  exact eq.eqTrans
    (project_basis p Q D I zero hp hQ hD)

theorem project_scalar_unit (p Q D I R S s b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd p Q) (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffScale Q D b (coeffUnit Q D R S)) ≐
      coeffScale p I b (coeffUnit p I zero s) := by
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ b (project_unit p Q D I R S s hp hQ hi hD hR))
  rw [coordinate_scale, coordinate_scale]
  exact FiniteAlgebra.project_scale _ _ _ _ _ _ (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hQ) div hD

#print axioms project_scalar_unit
#print axioms project_additive
#print axioms project_unit

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
