import IPRADerivations.Algebra.FiniteSeries.EvenProjection
import IPRADerivations.Algebra.FiniteAlgebra.Monic.EvenVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEval
import IPRADerivations.Algebra.FiniteSeries.ShiftedRetraction

import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # Reading the translated generator

Evaluate the even part at X − 1. This takes (1 + γ²)^i back to X^i
for each i below the base width. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (evenRows evenVector subst_evenVector even_vector_at even_vector_zero
  even_vector_add even_vector_scale even_vector_basis even_vector_odd)
export LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
  (evenData subst_evenData evenRetraction even_retraction_at even_additive even_scale even_power odd_power)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorMinusOne (q D R S : PTm n) :=
  coeffAdd q D (MonicBasis.basis q D one) (coeffScale q D (pred q) (coeffUnit q D R S))
ipra_subst generatorMinusOne [subst_coeffAdd,MonicBasis.subst_basis,subst_coeffScale,subst_coeffUnit]

def evenShiftData (q D R S : PTm n) := evenData q D R S (generatorMinusOne q D R S)
ipra_subst evenShiftData [subst_evenData,subst_generatorMinusOne]

theorem generator_minus_one_add (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffAdd q D (generatorMinusOne q D R S) (coeffUnit q D R S) ≐
      MonicBasis.basis q D one := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  have u := unit_square q D R S hq d hR
  have fixed := (scalar_right_congr q D one u.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans u)
  have basis := MonicBasis.generator_power q D R S one hq hD hR hD
  have normalized := (coeff_power_unit q D R S (MonicBasis.basis q D one) one hq d hR).eqTrans basis
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) ((add_comm_vec _ _ _ _).eqTrans
    (coeff_add_inverse _ _ _ pos fixed))).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) normalized.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans normalized)

theorem even_shifted_power (q D R S r s i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction
      (monicPower q (two*D) r s (shiftedSquare q (two*D) r s (MonicBasis.basis q (two*D) one)) i)
      (evenShiftData q D R S) ≐ generatorPower q D R S i := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  refine Prf.eqTrans ?_ (coeff_power_congr _ _ _ _
    (generator_minus_one_add q D R S hq hD hR) (.eqRefl _))
  refine map_shifted_square_power evenRetraction _ _ _ _ _ _ _ _ _ _ _ hq d hR
    (Common.one_le_two_mul D d) hr (even_additive _ _ _ _ _ pos) (even_scale _ _ _ _ _ pos) ?_
  ipra_enter [hj] with [hq,d,hR,hr,hi] using [subst_coeffPower,subst_evenShiftData,
    subst_generatorMinusOne,MonicBasis.subst_basis,pw]
  exact even_power _ _ _ _ _ _ _ _ hq d hR hr (lt_of_lt_of_le hj hi)

#print axioms generator_minus_one_add
#print axioms even_shifted_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
