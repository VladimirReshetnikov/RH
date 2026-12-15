import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisOutside
import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProjectDivisibleScale

/-! # Truncating the generator at the projection width

Below the original degree the power is a basis vector outside the
target. At full width use the defining relation and reduce its factor
of the new modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_basis basis_outside)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)

variable [Coefficients] [MonicCoefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_generator_power (p Q D I R S U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hdvd : Γ ⊢[PRAAx] dvd p Q)
    (hI : Γ ⊢[PRAAx] le I D) (hD : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] coeffPower Q D R S (basis Q D one) D ≐ coeffScale Q D p U) :
    Γ ⊢[PRAAx] inst2 projectBody (coeffPower Q D R S (basis Q D one) I) (pairT p I) ≐
      coeffZero p I := by
  ipra_cases (lt_or_eq_of_le hI) as [small,full] with [hp,hQ,hdvd,hI,hD,hR,root]
  · have e := generator_power Q D R S I hQ hD hR small
    rw [coordinate_zero]
    refine (congrInst2 projectBody e (.eqRefl _)).eqTrans ((project_body _ _ _).eqTrans ?_)
    exact (project_basis p Q D I I hp hQ hI).eqTrans (basis_outside p I I hp (le_refl I))
  · have e := (coeff_power_congr Q D R S (.eqRefl _) full).eqTrans root
    exact (congrInst2 projectBody e (.eqRefl _)).eqTrans
      (project_modulus_scale _ _ _ _ _ (le_trans Common.one_le_two hp)
        (le_trans Common.one_le_two hQ) hdvd hI)

#print axioms project_generator_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
