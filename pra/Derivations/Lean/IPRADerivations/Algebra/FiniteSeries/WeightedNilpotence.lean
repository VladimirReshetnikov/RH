import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.DivisibleDescent
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScalars
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection

/-! # The generator of a reduced weighted packet is nilpotent

Let a monic packet of modulus `Q`, `p ∣ Q`, have a generator `X` with
`X^e = p·V`, and let the reduction modulo `p` be a coefficient homomorphism
onto a packet of modulus `p`. Then the generator of the reduced packet has
`X^e = 0` (`projected_generator_power`): the reduction commutes with powers
(`coeff_map_power`), sends the generator to the generator (`project_basis`)
and a multiple of `p` to zero (`project_multiple_zero`).

For the weighted packet `X^D = p·u` this gives `X^m = 0` in the reduction for
every `m ≥ D` (`weighted_generator_nilpotent`), the hypothesis of
`frobenius_power_scalar` and `square_root_scalar`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] in
/-- If `X^e` is a multiple of `p` before the reduction, then `X^e = 0` after it. -/
theorem projected_generator_power (p Q D I R S r s e V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hI : Γ ⊢[PRAAx] le I D)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I r s (pairT p I))
    (root : Γ ⊢[PRAAx] coeffPower Q D R S (basis Q D one) e ≐ coeffScale Q D p V) :
    Γ ⊢[PRAAx] coeffPower p I r s (basis p I one) e ≐ coeffZero p I := by
  have qpos := le_trans Common.one_le_two hQ
  have gen : Γ ⊢[PRAAx] inst2 projectBody (basis Q D one) (pairT p I) ≐ basis p I one :=
    (project_body p I _).eqTrans (project_basis p Q D I one hp hQ hI)
  exact (power_base_congr' p I r s e gen).eqSymm.eqTrans
    ((coeff_map_power projectBody Q D R S p I r s (pairT p I) (basis Q D one) e hom).eqSymm.eqTrans
      (project_multiple_zero p Q D I _ V hp qpos hdiv hI root))

/-- In the reduction of the weighted packet `X^D = p·u`, the generator has `X^m = 0` for `m ≥ D`. -/
theorem weighted_generator_nilpotent (p Q D I S u r s m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D)
    (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody Q D (weightedRoot Q p u) S p I r s (pairT p I))
    (hm : Γ ⊢[PRAAx] le D m) :
    Γ ⊢[PRAAx] coeffPower p I r s (basis p I one) m ≐ coeffZero p I :=
  coeff_power_zero_of_le p I r s _ D m hp hI hr
    (projected_generator_power p Q D I _ S r s D _ hp hQ hdiv hID hom
      (LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients.weighted_root_power Q p D S u hQ hD)) hm

#print axioms projected_generator_power
#print axioms weighted_generator_nilpotent

end LeanProofs.IPRA.Algebra.FiniteSeries
