import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare
import IPRADerivations.Algebra.FiniteAlgebra.Monic.GeneratorRelation
import IPRADerivations.Algebra.FiniteAlgebra.Monic.EvenVector
import IPRADerivations.Algebra.PolynomialWords.WeightedBinomial

/-! # Relations for a monic generator

Prescribe a top power by a vector or by a scalar multiple of p.
Changing the defining relation leaves all lower even powers unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation generator_relation_lt decode_generator_relation)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open Coefficients

variable [Coefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_even_agreement (q D R S r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q (two*D))) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    Γ ⊢[PRAAx] evenAgreement q (two*D) R S r s (basis q (two*D) one) (basis q (two*D) one) D := by
  have hF := doubled_degree D hD
  unfold evenAgreement
  ipra_enter [hi] with [hq,hF,hR,hr] using [subst_coeffPower,subst_basis,pw]
  have hit := Order.mul_lt_mul_left Common.one_le_two hi
  ipra_scope j sh Δ shifting [q,D,R,S,r,s]
  exact (generator_power q' (two*D') R' S' (two*j) hq hF hR hit).eqTrans
    (generator_power q' (two*D') r' s' (two*j) hq hF hr hit).eqSymm

variable [CoordinateCoefficients]

theorem generator_vector (q F S B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) :
    Γ ⊢[PRAAx] coeffPower q F (generatorRelation q F B) S (basis q F one) F ≐ coeffScale q F one B := by
  have pos := le_trans Common.one_le_two hq
  rw [CoordinateCoefficients.coordinate_scale]
  exact (generator_relation _ _ _ _ hq hF (generator_relation_lt _ _ _ pos)).eqTrans
    (decode_generator_relation _ _ _ pos)

variable [ModularCoefficients]

theorem weighted_root_power (q p D S u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    Γ ⊢[PRAAx] coeffPower q D R S (basis q D one) D ≐
      coeffScale q D p (coeffScale q D u (coeffUnit q D R S)) := by
  have pos := le_trans Common.one_le_two hq
  refine (binomial_root q D S (rem (p*u) q) hq hD (div_mod_at (x := p*u) (Common.pos_of_one_le pos)).andE₂).eqTrans ?_
  exact (coeff_scale_rem _ _ _ _ pos).eqSymm.eqTrans (scale_mul _ _ _ _ _ pos).eqSymm

#print axioms monic_even_agreement
#print axioms generator_vector
#print axioms weighted_root_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
