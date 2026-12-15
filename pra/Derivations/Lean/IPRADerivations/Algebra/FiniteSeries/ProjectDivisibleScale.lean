import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Reduction kills scalar multiples of the smaller modulus -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)

variable [Coefficients] [CoordinateCoefficients] [ModularCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_modulus_scale (p q D I A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (div : Γ ⊢[PRAAx] dvd p q) (short : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] inst2 projectBody (coeffScale q D p A) (pairT p I) ≐ coeffZero p I := by
  refine (project_body _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (ModularCoefficients.coeff_scale_dvd p I p (scalarVector p I one A)
    hp (dvd_self' (Common.pos_of_one_le hp)))
  rw [coordinate_scale, coordinate_scale]
  exact FiniteAlgebra.project_scale _ _ _ _ _ _ hp hq div short

#print axioms project_modulus_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
