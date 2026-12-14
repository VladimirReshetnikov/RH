import IPRADerivations.Algebra.FiniteSeries.TwistStep

/-! # Accumulate a single twist relation by bounded induction

At every index i, the original series is the product of the i-th
twist and a dilation. Both programs retain the required support. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (subst_run orbit orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_seed (q F R S d L z s A : PTm n) :
    Γ ⊢[PRAAx] twistOrbit q F R S d L z s A zero ≐ A :=
  run_zero _ _ _

theorem twist_factor_seed (q F R S d L z s W : PTm n) :
    Γ ⊢[PRAAx] twistFactors q F R S d L z s W zero ≐ jetUnit q F R S (wordLength d L) :=
  run_zero _ _ _

theorem twist_iterate (q F R S d L z s p A W i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) W)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (step : Γ ⊢[PRAAx] A ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s A) (wordDilation q F d L p W)) :
    let N := wordLength d L
    let Q := twistOrbit q F R S d L z s A i
    let C := twistFactors q F R S d L z s W i
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N Q ⋏
      (jetSupport wordMask (pairT d L) q F N C ⋏
        (A ≐ jetMul q F R S N Q (wordDilation q F d L p C))) := by
  dsimp only
  ipra_binduct i using [subst_jetSupport,subst_twistOrbit,subst_twistFactors,subst_jetMul,subst_wordDilation]
  · refine .andI ?_ (.andI ?_ ?_)
    · ipra_rw [twist_seed] using [subst_jetSupport]
      exact hA
    · ipra_rw [twist_factor_seed] using [subst_jetSupport]
      exact jet_support_const _ _ _ _ _ _ (word_mask_zero _ _)
    refine fixed.eqSymm.eqTrans (jet_mul_congr _ _ _ _ _ (twist_seed _ _ _ _ _ _ _ _ _).eqSymm ?_)
    exact (word_dilation_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (word_dilation_congr _ _ _ _ _ (twist_factor_seed _ _ _ _ _ _ _ _ _).eqSymm)
  · ipra_step [ih] with [hq,hF,hR,hW,step] using [subst_jetSupport,subst_twistOrbit,subst_twistFactors,
      subst_jetMul,subst_wordDilation,subst_wordLength,subst_wordTwist,pw]
    refine .andI ?_ (.andI ?_ ?_)
    · ipra_rw [twist_orbit_succ] using [subst_jetSupport]
      exact word_twist_support _ _ _ _ _ _ _ _ _ ih.andE₁
    · ipra_rw [twist_factors_succ] using [subst_jetSupport]
      exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _)
        (word_twist_support _ _ _ _ _ _ _ _ _ ih.andE₂.andE₁) hW
    refine (twist_next _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hW ih.andE₁ ih.andE₂.andE₁
      step ih.andE₂.andE₂).eqTrans ?_
    exact jet_mul_congr _ _ _ _ _ (twist_orbit_succ _ _ _ _ _ _ _ _ _ _).eqSymm
      (word_dilation_congr _ _ _ _ _ (twist_factors_succ _ _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms twist_seed
#print axioms twist_factor_seed
#print axioms twist_iterate

end LeanProofs.IPRA.Algebra.FiniteSeries
