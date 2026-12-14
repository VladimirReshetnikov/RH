import IPRADerivations.Algebra.FiniteSeries.EulerActions
import IPRADerivations.Algebra.FiniteSeries.CartesianSums

/-! # Summing an Euler recurrence through a cutoff

If δf₀ = 0 and δfᵢ₊₁ = gᵢ D, the derivative of the sum through m
is the preceding prefix of g times D. Restore its final term when
that term times D vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def eulerSteps (f g : PTm 2) (q F R S d L x y D m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    wordEuler (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
      (inst2 f (succ (var 0)) (Syn.shift x)) ≐
    jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (wordLength (Syn.shift d) (Syn.shift L)) (inst2 g (var 0) (Syn.shift y)) (Syn.shift D))
omit [Coefficients] in
ipra_subst eulerSteps [subst_wordEuler,subst_jetMul,subst_wordLength,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem word_euler_prefix (f g : PTm 2) (q F R S d L x y D m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (start : Γ ⊢[PRAAx] wordEuler q F d L (inst2 f zero x) ≐ jetZero q F (wordLength d L))
    (step : Γ ⊢[PRAAx] eulerSteps f g q F R S d L x y D m) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetSum f q F N (succ m) x) ≐
      jetMul q F R S N (jetSum g q F N m y) D := by
  dsimp only
  unfold eulerSteps at step
  ipra_induct_upto m using [subst_wordEuler,subst_jetSum,subst_wordLength,subst_jetMul]
  · refine (word_euler_congr _ _ _ _ (jet_sum_succ _ _ _ _ _ _)).eqTrans ?_
    refine (word_euler_add _ _ _ _ _ _ hq).eqTrans ?_
    have a := (word_euler_congr (Γ := Γ) q F d L (jet_sum_zero f q F (wordLength d L) x)).eqTrans
      (word_euler_zero _ _ _ _)
    have b := (jet_mul_congr (Γ := Γ) q F R S (wordLength d L) (jet_sum_zero g q F (wordLength d L) y)
      (.eqRefl D)).eqTrans (jet_zero_mul _ _ _ _ _ _)
    exact (jet_add_congr _ _ _ a (start.eqTrans b.eqSymm)).eqTrans (jet_zero_add_mul _ _ _ _ _ _ _ hq)
  · ipra_step [ih,hi] with [hq] using [subst_wordEuler,subst_jetSum,subst_wordLength,subst_jetMul]
    refine (word_euler_congr _ _ _ _ (jet_sum_succ _ _ _ _ _ _)).eqTrans ?_
    refine (word_euler_add _ _ _ _ _ _ hq).eqTrans ?_
    refine (jet_add_congr _ _ _ ih (step.allOpen.wk2.impE hi)).eqTrans ?_
    exact (jet_add_mul _ _ _ _ _ _ _ _ hq).eqSymm.eqTrans
      (jet_mul_congr _ _ _ _ _ (jet_sum_succ _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem word_euler_sum (f g : PTm 2) (q F R S d L x y D m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (start : Γ ⊢[PRAAx] wordEuler q F d L (inst2 f zero x) ≐ jetZero q F (wordLength d L))
    (step : Γ ⊢[PRAAx] eulerSteps f g q F R S d L x y D m)
    (last : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) (inst2 g m y) D ≐ jetZero q F (wordLength d L)) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetSum f q F N (succ m) x) ≐
      jetMul q F R S N (jetSum g q F N (succ m) y) D := by
  refine (word_euler_prefix _ _ _ _ _ _ _ _ _ _ _ _ hq start step).eqTrans (Prf.eqSymm ?_)
  refine (jet_mul_congr _ _ _ _ _ (jet_sum_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans ?_
  exact (jet_add_comm _ _ _ _ _).eqTrans ((jet_add_congr _ _ _ last (.eqRefl _)).eqTrans
    (jet_zero_add_mul _ _ _ _ _ _ _ hq))

#print axioms word_euler_prefix
#print axioms word_euler_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
