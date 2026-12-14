import IPRADerivations.Algebra.FiniteSeries.EulerOperator
import IPRADerivations.Algebra.FiniteSeries.DilationConstants
import IPRADerivations.Algebra.FiniteSeries.OrderPower

/-! # Scalar and coefficient actions on Euler derivatives -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_euler_zero (q F d L : PTm n) :
    Γ ⊢[PRAAx] wordEuler q F d L (jetZero q F (wordLength d L)) ≐ jetZero q F (wordLength d L) :=
  degree_weights_zero _ _ _ _ _ _

theorem word_euler_scale (q F d L c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetScale q F N c A) ≐ jetScale q F N c (wordEuler q F d L A) :=
  degree_weights_scale _ _ _ _ _ _ _ _ hq

theorem word_euler_act (q F R S d L X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetAct q F R S N X A) ≐ jetAct q F R S N X (wordEuler q F d L A) :=
  degree_weights_act _ _ _ _ _ _ _ _ _ _ hq hF

theorem word_euler_vanish (q F d L A a : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) A a) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d L) (wordEuler q F d L A) a := by
  unfold jetVanish
  ipra_enter [hi,ha] with [hA] using [subst_wordEuler,subst_jetVanish,subst_wordLength]
  refine (word_euler_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_vanish_at _ _ _ _ _ _ hA hi ha)).eqTrans (scalar_zero_vec _ _ _)

#print axioms word_euler_zero
#print axioms word_euler_scale
#print axioms word_euler_act
#print axioms word_euler_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
