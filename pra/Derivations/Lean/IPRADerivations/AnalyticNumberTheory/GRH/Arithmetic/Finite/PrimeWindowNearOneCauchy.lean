import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCauchyScaledCircle
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation

/-! Read the first coefficient of the translated polynomial as the
original Horner derivative and apply the finite Cauchy estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneCauchy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (horner hornerF qzero horner_zero horner_succ)
open GaussianRationalHornerDerivative (derivativePrefix prefixF prefix_zero prefix_succ)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qmul_zero_left qzero_canonical quotient quotient_length quotient_lookup)
open GaussianRationalTranslation (translated translated_length translated_coefficient_canonical ascending_coefficient
  evaluate_congr)
open GaussianRationalTranslationStages (stage_index_congr stage_zero stage_succ remaining)
open GaussianReciprocalHorner (qadd_zero_right)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle coefficient_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def prefixAgreement (C z d j : PTm n) : Fm PTm n :=
  horner (quotient C z d) z j ≐ derivativePrefix C z (succ j)
ipra_subst prefixAgreement

private theorem prefix_base (C z d : PTm n) : Γ ⊢[PRAAx] prefixAgreement C z d zero := by
  have h : Γ ⊢[PRAAx] derivativePrefix C z one ≐ qzero :=
    (prefix_succ C z zero).eqTrans ((qadd_congr
      ((qmul_congr (prefix_zero C z) (.eqRefl z)).eqTrans (qmul_zero_left z))
      (horner_zero C z)).eqTrans (qadd_zero_right qzero qzero_canonical))
  exact (horner_zero _ _).eqTrans h.eqSymm

private theorem prefix_step (C z d j : PTm n) (hj : Γ ⊢[PRAAx] lt j d)
    (ih : Γ ⊢[PRAAx] prefixAgreement C z d j) : Γ ⊢[PRAAx] prefixAgreement C z d (succ j) :=
  (horner_succ (quotient C z d) z j).eqTrans
    ((qadd_congr (qmul_congr ih (.eqRefl z)) (quotient_lookup C z d j hj)).eqTrans
      (prefix_succ C z (succ j)).eqSymm)

private theorem prefix_agreement (C z d j : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] prefixAgreement C z d j := by
  let sh (t : PTm n) := Syn.shift t
  let I := prefixAgreement (sh C) (sh z) (sh d) (var 0)
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst j) := by
    refine qfIndAtMost hj trivial ?_ ?_
    · simpa only [I,sh,subst_prefixAgreement,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
        using prefix_base (Γ := Γ) C z d
    · simp only [I,sh,subst_prefixAgreement,subst_repl_shift,Syn.subst_var,Syn.repl_zero]
      exact .impI (prefix_step _ _ _ _ Prf.hyp0 Prf.hyp1)
  simpa only [I,sh,subst_prefixAgreement,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using result

/-- The first Taylor coefficient about the rational query equals the
derivative of the original descending Horner evaluation. -/
theorem first_coefficient (C d z : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] coefficient (translated C d z) d one ≐ GaussianRationalHornerDerivative.evaluate C z := by
  have stage : Γ ⊢[PRAAx] GaussianRationalTranslationStages.stage C d z one ≐ quotient C z d := by
    refine (stage_succ C d z zero).eqTrans ?_
    dsimp only [remaining]
    ipra_congr (quotient (var 0) (var 1) (var 2) : PTm 3) with
      [stage_zero C d z,.eqRefl z,monus_zero d]
  have exactDerivative : Γ ⊢[PRAAx] GaussianRationalHorner.evaluate (quotient C z d) z ≐
      GaussianRationalHornerDerivative.evaluate C z :=
    (congrAp3 hornerF (quotient_length C z d) (.eqRefl _) (.eqRefl _)).eqTrans
      ((prefix_agreement C z d d (le_refl d)).eqTrans
        (congrAp3 prefixF hC.eqSymm (.eqRefl _) (.eqRefl _)))
  exact (ascending_coefficient C d z one hd).eqTrans
    ((evaluate_congr stage (.eqRefl _)).eqTrans exactDerivative)

/-- A uniform circle bound on the translated polynomial yields the
corresponding bound on the genuine Horner derivative at its center. -/
theorem derivative_bound (C d z D A : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] evaluatedCircle (translated C d z) (radiusPoint one D) A one) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate C z) (D*A) one := by
  let F := translated C d z
  have hIndex : Γ ⊢[PRAAx] lt one (succ d) := Order.lt_succ_of_le hd
  have can := translated_coefficient_canonical (Γ := Γ) C d z (monus d one) (Common.monus_le_self d one)
  have cap := coefficient_bound F d one one D A one (translated_length C d z) hIndex can
    (le_refl one) hD (le_refl one) h
  exact bound_congr (first_coefficient C d z hd hC) (congrMul (Common.pw_one D) (.eqRefl A))
    ((congrMul (Common.pw_one one) (.eqRefl one)).eqTrans (one_mul one)) cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneCauchy
