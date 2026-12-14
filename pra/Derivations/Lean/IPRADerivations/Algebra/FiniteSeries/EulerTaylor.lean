import IPRADerivations.Algebra.FiniteSeries.EulerLinear
import IPRADerivations.Algebra.FiniteSeries.EulerSums
import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.LinearForm

/-! # Euler derivatives of finite Taylor sums on a linear argument

A coefficient equation (i+1) fᵢ₊₁ = c gᵢ lifts to the equation
δf(Z) = g(Z) cZ when the final product lies beyond the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem euler_taylor_term (f : PTm 2) (q F R S d L Z x i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (inst2 (taylorBody f) i (taylorData q F R S N Z x)) ≐
      jetAct q F R S N (coeffScale q F i (inst2 f i x)) (jetPower q F R S N Z i) := by
  have pos := le_trans Common.one_le_two hq
  refine (word_euler_congr _ _ _ _ (taylor_body_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (word_euler_act _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (word_linear_power _ _ _ _ _ _ _ _ hq hF hR hZ linear)).eqTrans ?_
  exact (jet_act_scale _ _ _ _ _ _ _ _ pos hF).eqTrans (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqSymm

theorem euler_taylor_step (f g : PTm 2) (q F R S d L Z x y c i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L Z)
    (row : Γ ⊢[PRAAx] coeffScale q F (succ i) (inst2 f (succ i) x) ≐ coeffScale q F c (inst2 g i y)) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (inst2 (taylorBody f) (succ i) (taylorData q F R S N Z x)) ≐
      jetMul q F R S N (inst2 (taylorBody g) i (taylorData q F R S N Z y)) (jetScale q F N c Z) := by
  have pos := le_trans Common.one_le_two hq
  refine (euler_taylor_term _ _ _ _ _ _ _ _ _ _ hq hF hR hZ linear).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ row (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm).eqTrans ?_
  exact (jet_mul_scaled _ _ _ _ _ _ _ _ pos hF).eqTrans
    (jet_mul_congr _ _ _ _ _ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem euler_taylor_at (f g : PTm 2) (q F R S d L Z x y c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L Z)
    (low : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) Z (wordBlock d L))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (succ (var 0)) (inst2 f (succ (var 0)) (Syn.shift x)) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift c) (inst2 g (var 0) (Syn.shift y)))) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (taylorAt f q F R S N (succ d) Z x) ≐
      jetMul q F R S N (taylorAt g q F R S N (succ d) Z y) (jetScale q F N c Z) := by
  have pos := le_trans Common.one_le_two hq
  refine word_euler_sum _ _ _ _ _ _ _ _ _ _ _ _ pos ?_ ?_ ?_
  · refine (euler_taylor_term _ _ _ _ _ _ _ _ _ _ hq hF hR hZ linear).eqTrans ?_
    exact (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqTrans (jet_scale_zero _ _ _ _ pos)
  · unfold eulerSteps
    ipra_enter [hi] with [hq,hF,hR,hZ,linear] using [subst_wordLength,subst_taylorData,
      subst_jetScale,subst_jetSupport,subst_wordLinear,pw]
    exact euler_taylor_step _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hZ linear (rows.allOpen.wk.impE hi)
  · refine (jet_mul_congr _ _ _ _ _ (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_vanish_zero_mul _ _ _ _ _ _ _ _ _
      (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low))
      (jet_vanish_scale _ _ _ _ _ _ low)
      (le_congr (.eqRefl _) (mul_succ (wordBlock d L) d) (le_refl _))

#print axioms euler_taylor_term
#print axioms euler_taylor_step
#print axioms euler_taylor_at

end LeanProofs.IPRA.Algebra.FiniteSeries
