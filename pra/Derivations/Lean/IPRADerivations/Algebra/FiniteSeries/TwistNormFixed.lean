import IPRADerivations.Algebra.FiniteSeries.TwistNormProduct
import IPRADerivations.Algebra.FiniteSeries.CommonPower

/-! # Twist norms of fixed factors

A fixed factor contributes its ordinary m-th power. This cancels a
norm equal to the same power of its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.TraceInvariant (run_zero)
open LeanProofs.IPRA.Foundations.Iteration (orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_orbit_fixed (q F R S d L z s B i : PTm n)
    (inv : Γ ⊢[PRAAx] wordTwist q F R S d L z s B ≐ B) :
    Γ ⊢[PRAAx] twistOrbit q F R S d L z s B i ≐ B := by
  ipra_induct i using [subst_twistOrbit]
  · exact run_zero _ _ _
  · ipra_step [ih] with [inv] using [subst_wordTwist,subst_twistOrbit]
    exact (twist_orbit_succ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((word_twist_congr _ _ _ _ _ _ _ _ ih).eqTrans inv)

theorem twist_norm_fixed (q F R S d L z s B m : PTm n)
    (inv : Γ ⊢[PRAAx] wordTwist q F R S d L z s B ≐ B) :
    Γ ⊢[PRAAx] twistNorm q F R S d L z s B m ≐ jetPower q F R S (wordLength d L) B m := by
  refine Prf.eqTrans ?_ (jet_product_constant _ _ _ _ _ _ _)
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [inv] using [subst_wordTwist,subst_tripleData]
  exact (orbit_at _ _ _ _).eqTrans (twist_orbit_fixed _ _ _ _ _ _ _ _ _ _ inv)

theorem twist_norm_cancel (q F R S d L z s A B E m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (inv : Γ ⊢[PRAAx] wordTwist q F R S d L z s B ≐ B)
    (cancel : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) B E ≐ jetUnit q F R S (wordLength d L))
    (norm : Γ ⊢[PRAAx] twistNorm q F R S d L z s A m ≐ jetPower q F R S (wordLength d L) E m) :
    let N := wordLength d L
    Γ ⊢[PRAAx] twistNorm q F R S d L z s (jetMul q F R S N A B) m ≐ jetUnit q F R S N := by
  refine (twist_norm_mul _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA hB).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ norm (twist_norm_fixed _ _ _ _ _ _ _ _ _ _ inv)).eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (jet_power_congr _ _ _ _ _ cancel (.eqRefl _)).eqTrans (jet_unit_power _ _ _ _ _ _ hq hF hR)

#print axioms twist_orbit_fixed
#print axioms twist_norm_fixed
#print axioms twist_norm_cancel

end LeanProofs.IPRA.Algebra.FiniteSeries
