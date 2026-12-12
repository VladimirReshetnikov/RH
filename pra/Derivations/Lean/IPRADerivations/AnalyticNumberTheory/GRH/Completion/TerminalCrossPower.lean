import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.InductTactics

/-! Take a positive integer root of a Gaussian rational disk estimate.
The squared norm and every denominator are kept exact throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_mul normSq_one power power_zero power_succ
  subst_power subst_normSq)
open GaussianFieldTactics (power_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_iff)
open RationalNonnegativePowerOrder (natural_power_order_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] normSq u ≐ normSq v := by
  ipra_congr (normSq (var 0) : PTm 1) with [h] using [subst_normSq]

theorem norm_power (u k : PTm n) :
    Γ ⊢[PRAAx] normSq (power u k) ≐ pw (normSq u) k := by
  ipra_induct_upto k
  · exact (norm_congr (power_zero _)).eqTrans (normSq_one.eqTrans (pw_zero _).eqSymm)
  · ipra_step [ih,_hk] using [subst_power,subst_normSq]
    exact (norm_congr (power_succ _ _)).eqTrans ((normSq_mul _ _).eqTrans
      ((congrMul ih (.eqRefl _)).eqTrans (pw_succ _ _).eqSymm))

theorem reflect (q A B k : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (GaussianRationalReciprocal.power q k) (pw A k) (pw B k)) :
    Γ ⊢[PRAAx] bounded q A B := by
  let u := rawGaussian q
  let D := rawDen q
  have hd := raw_den_positive (Γ := Γ) q
  have rep := raw_represents (Γ := Γ) q
  have high := (bounded_iff _ _ _ _ _ (pw_one_le hd k) (pw_one_le hB k)
    (power_represents k hd rep)).iffMp h
  apply (bounded_iff q u D A B hd hB rep).iffMpr
  apply natural_power_order_reflect _ _ _ hk
  refine le_congr ?_ ?_ high
  · exact (congrMul (pw_mul_bases B B k).eqSymm (norm_power u k)).eqTrans (pw_mul_bases _ _ k).eqSymm
  · exact (congrMul (pw_mul_bases A A k).eqSymm (pw_mul_bases D D k).eqSymm).eqTrans
      (pw_mul_bases _ _ k).eqSymm

#print axioms reflect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPower
