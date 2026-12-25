import IPRADerivations.Algebra.FiniteSeries.ScalarSeparation
import IPRADerivations.Algebra.FiniteSeries.ScalarPowerCalculus
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitivePowerPeriod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.Core.OrderTactics

/-! # Reading a scalar power relation modulo a prime

An element of exact period gives separated powers at precision one.
The constant coordinate of a scalar in a monic quotient gives its residue.
Together these let us read a power relation as a natural sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open ModularArithmetic (primitivePeriod subst_primitivePeriod primitive_period_nontrivial
  scalar_vector_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W D : PTm n}

def scalarTerms (r : PTm 2) : PTm 2 :=
  inst2 r (var 0) (sndT (var 1)) * pw (fstT (var 1)) (var 0)

theorem scalar_terms_at (r : PTm 2) (w y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalarTerms r) i (pairT w y) ≐ inst2 r i y * pw w i := by
  ipra_eval! [scalarTerms,subst_inst2,pw,subst_ap2]

variable [Coefficients] [ModularCoefficients] {F R S : PTm n}

theorem scalar_separated_powers (S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p one) F))
    (root : Γ ⊢[PRAAx] primitivePeriod p W D) :
    Γ ⊢[PRAAx] separatedPowers (pw p one) F R S (coeffScalar (pw p one) F R S W) D := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_refl one))
  refine separated_powers_of_errors p one F R S _ D hp.andE₁ (le_refl one) hF hR ?_ ?_
  · refine (coeff_scalar_power _ _ _ _ _ _ hq hF hR).eqTrans ?_
    exact coeff_scalar_of_one _ _ _ _ _ hq hF hR
      ((congrAp2 remF (.eqRefl _) (Common.pw_one p)).eqTrans root.andE₁)
  · ipra_enter [hi,ne] with [hp,hq,hF,hR,root] using
      [subst_prime,subst_primitivePeriod,subst_coeffScalar,subst_separationError,subst_coeffPower,pw]
    ipra_rw [coeff_scalar_power _ _ _ _ _ _ hq hF hR] using [subst_separationError]
    exact scalar_separation_error _ _ _ _ _ _ hp (le_refl one) hF hR
      (primitive_period_nontrivial root (OrderTactics.one_le_of_ne_zero ne) hi)

theorem scalar_power_read (r : PTm 2) (S W m y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] scalarPowerSum r p F R S (coeffScalar p F R S W) m y ≐
      coeffScalar p F R S (ap2 (sumF (scalarTerms r)) m (pairT W y)) := by
  have pos := le_trans Common.one_le_two hp
  refine fold_scalar_multiples (scalarPowerBody r) (scalarTerms r) p F m _ _ _ pos ?_
  ipra_enter [_hi] with [hp,pos,hF,hR] using
    [subst_productData,subst_coeffScalar,subst_coeffUnit,subst_pairT,pw]
  refine (scalar_power_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (coeff_power_scaled_unit _ _ _ _ _ _ hp hF hR)).eqTrans ?_
  exact (scale_mul _ _ _ _ _ pos).eqTrans
    (scale_scalar_congr _ _ _ (scalar_terms_at _ _ _ _).eqSymm)

variable [MonicCoefficients] [CoordinateCoefficients]

omit [ModularCoefficients] in
theorem coeff_scalar_at_zero (S a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] entry (coeffScalar p F R S a) zero ≐ rem a p := by
  have unit := MonicCoefficients.unit_basis p F R S hp hF hR
  have e := (entry_congr unit (.eqRefl zero)).eqTrans
    ((basis_at p F zero zero hp hF).eqTrans (eqb_of_eq (.eqRefl zero)))
  unfold coeffScalar
  rw [CoordinateCoefficients.coordinate_scale]
  exact (scalar_vector_at p F a _ zero hF).eqTrans
    (rem_of_eq ((congrMul (.eqRefl a) e).eqTrans (Common.mul_one_right a)))

theorem scalar_relation_rem (r : PTm 2) (W m y j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (eq : Γ ⊢[PRAAx] scalarPowerSum r p F R S (coeffScalar p F R S W) m y ≐
      coeffPower p F R S (coeffScalar p F R S W) j) :
    Γ ⊢[PRAAx] rem (ap2 (sumF (scalarTerms r)) m (pairT W y)) p ≐ rem (pw W j) p := by
  have e := (scalar_power_read r S W m y hp hF hR).eqSymm.eqTrans
    (eq.eqTrans (coeff_scalar_power _ _ _ _ _ _ hp hF hR))
  exact (coeff_scalar_at_zero S _ hp hF hR).eqSymm.eqTrans
    ((entry_congr e (.eqRefl zero)).eqTrans (coeff_scalar_at_zero S _ hp hF hR))

#print axioms scalar_terms_at
#print axioms scalar_separated_powers
#print axioms scalar_power_read
#print axioms coeff_scalar_at_zero
#print axioms scalar_relation_rem

end LeanProofs.IPRA.Algebra.FiniteSeries
