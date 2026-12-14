import IPRADerivations.Algebra.FiniteSeries.TwistNormProduct
import IPRADerivations.Algebra.FiniteSeries.TwistIteration
import IPRADerivations.Algebra.FiniteSeries.TwistInverse
import IPRADerivations.Algebra.FiniteSeries.WordFamily

/-! # A twist fixes the norm of a complete cycle

Twisting the norm moves its first factor to the end. Compare the two
orders of multiplication directly, so the seed need not be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.Iteration (orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_norm_support (q F R S d L z s A m : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L)
      (twistNorm q F R S d L z s A m) := by
  refine jet_support_product wordMask (Foundations.Iteration.orbit twistBody)
    (pairT d L) q F R S (wordLength d L) m (pairT A (tripleData q F R S d L z s))
    (word_mask_zero _ _) (word_support_closed _ _) ?_
  ipra_enter [_hi] with [hA] using [subst_tripleData,subst_jetSupport,subst_wordLength]
  ipra_rw [orbit_at] using [subst_jetSupport]
  exact twist_orbit_support _ _ _ _ _ _ _ _ _ _ hA

theorem twist_norm_succ (q F R S d L z s A i : PTm n) :
    Γ ⊢[PRAAx] twistNorm q F R S d L z s A (succ i) ≐
      jetMul q F R S (wordLength d L) (twistNorm q F R S d L z s A i) (twistOrbit q F R S d L z s A i) :=
  (jet_product_succ _ _ _ _ _ _ _ _).eqTrans
    (jet_mul_congr _ _ _ _ _ (.eqRefl _) (orbit_at _ _ _ _))

theorem twist_norm_shift (q F R S d L z s A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A
      (wordTwist q F R S d L z s (twistNorm q F R S d L z s A i)) ≐
        twistNorm q F R S d L z s A (succ i) := by
  ipra_induct i using [subst_jetMul,subst_wordLength,subst_wordTwist,subst_twistNorm]
  · refine (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
    refine Prf.eqTrans ?_ (twist_norm_succ _ _ _ _ _ _ _ _ _ _).eqSymm
    refine jet_mul_congr _ _ _ _ _ ?_ (twist_seed _ _ _ _ _ _ _ _ _).eqSymm
    refine (word_twist_congr _ _ _ _ _ _ _ _ (jet_product_zero _ _ _ _ _ _ _)).eqTrans ?_
    exact (word_twist_unit _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_product_zero _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hF,hR,hA] using [subst_jetMul,subst_wordLength,
      subst_wordTwist,subst_twistNorm,subst_jetSupport,pw]
    refine Prf.eqTrans ?_ (twist_norm_succ _ _ _ _ _ _ _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ ih (twist_orbit_succ _ _ _ _ _ _ _ _ _ _).eqSymm)
    refine Prf.eqTrans ?_ (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm
    refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
    refine (word_twist_congr _ _ _ _ _ _ _ _ (twist_norm_succ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    exact word_twist_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
      (twist_norm_support _ _ _ _ _ _ _ _ _ _ hA) (twist_orbit_support _ _ _ _ _ _ _ _ _ _ hA)

theorem twist_norm_cycle (q F R S d L z s A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (cycle : Γ ⊢[PRAAx] twistOrbit q F R S d L z s A m ≐ A) :
    Γ ⊢[PRAAx] wordTwist q F R S d L z s (twistNorm q F R S d L z s A m) ≐
      twistNorm q F R S d L z s A m := by
  ipra_cases (zero_or_succ m) as [zeroM,next] with [hq,hF,hR,hA,cycle]
  · ipra_rw [zeroM] using [subst_wordTwist,subst_twistNorm]
    refine (word_twist_congr _ _ _ _ _ _ _ _ (jet_product_zero _ _ _ _ _ _ _)).eqTrans ?_
    exact (word_twist_unit _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_product_zero _ _ _ _ _ _ _).eqSymm
  · ipra_rw [next] at cycle using [subst_twistOrbit]
    ipra_rw [next] using [subst_wordTwist,subst_twistNorm]
    refine (word_twist_congr _ _ _ _ _ _ _ _ (twist_norm_succ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    refine (word_twist_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
      (twist_norm_support _ _ _ _ _ _ _ _ _ _ hA) (twist_orbit_support _ _ _ _ _ _ _ _ _ _ hA)).eqTrans ?_
    refine (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ ((twist_orbit_succ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans cycle)
      (.eqRefl _)).eqTrans (twist_norm_shift _ _ _ _ _ _ _ _ _ _ hq hF hR hA)

#print axioms twist_norm_support
#print axioms twist_norm_succ
#print axioms twist_norm_shift
#print axioms twist_norm_cycle

end LeanProofs.IPRA.Algebra.FiniteSeries
