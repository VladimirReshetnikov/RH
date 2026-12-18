import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Increment
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Coordinate
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Iteration

/-!
# Evaluation after all translations

At stage t the last t coordinates have been translated in the
coefficients. The first s−t coordinates are still translated at
the point. This leaves the value invariant at every step.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m P X s d N t : PTm n}

def stageValue (m P X s d N t : PTm n) :=
  value m (stage m P s d N t) (increment m X s (monus s t)) s (width d N t)
ipra_subst stageValue [subst_value,subst_stage,subst_increment,subst_width]

theorem stage_step (m X : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] bounded P s d N) (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] matEq (stageValue m P X s d N (succ t)) (stageValue m P X s d N t) m m := by
  have e := Common.monus_succ_of_lt ht
  have hk : Γ ⊢[PRAAx] lt (monus s (succ t)) s :=
    le_congr e (.eqRefl _) (Common.monus_le_self s t)
  unfold stageValue
  ipra_rw [stage_succ,width_succ,e] using [subst_matEq,subst_value,subst_increment]
  exact value_translate (increment_outside _ _ _ _) (stage_bounded m t hN b) (increment_next m X hk) hk

theorem stage_evaluation (m X : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] bounded P s d N) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] matEq (stageValue m P X s d N t) (value m P (increment m X s s) s d) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_stageValue,subst_value,subst_increment]
  · unfold stageValue
    ipra_rw [stage_zero,width_zero,monus_zero] using [subst_matEq,subst_value,subst_increment]
    exact matEq_refl _ _ _
  · ipra_step [ih,hi] with [hN,b,ht] using [subst_bounded,subst_matEq,subst_stageValue,
      subst_value,subst_increment]
    exact matEq_trans (stage_step _ _ hN b (lt_of_lt_of_le hi ht)) ih

theorem value_shifted (m X : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] bounded P s d N) :
    Γ ⊢[PRAAx] matEq (value m (shifted m P s d N) X s (width d N s))
      (value m P (increment m X s s) s d) m m := by
  have e := stage_evaluation m X hN b (le_refl _)
  unfold stageValue at e
  ipra_rw [monus_self] at e using [subst_matEq,subst_value,subst_increment]
  exact matEq_trans (matEq_of_eq (value_congr _ _ _ (increment_zero m X s)).eqSymm) e

#print axioms stage_step
#print axioms stage_evaluation
#print axioms value_shifted

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
