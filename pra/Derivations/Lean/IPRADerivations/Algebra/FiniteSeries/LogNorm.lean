import IPRADerivations.Algebra.FiniteSeries.LogOrbit

/-! # The logarithmic derivative of a twist norm

The product of iterates of a nonlinear twist gives the sum
of the corresponding linear twists on the derivative side. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem log_euler_norm (q F R S d L z s A U m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hU : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) U)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (row : Γ ⊢[PRAAx] logEuler q F R S d L A U) :
    Γ ⊢[PRAAx] logEuler q F R S d L (twistNorm q F R S d L z s A m)
      (twistSum q F R S d L z s U m) := by
  unfold logEuler
  ipra_induct m using [subst_wordEuler,subst_jetMul,subst_wordLength,subst_twistNorm,subst_twistSum]
  · have a : Γ ⊢[PRAAx] twistNorm q F R S d L z s A zero ≐ jetUnit q F R S (wordLength d L) :=
      jet_product_zero _ _ _ _ _ _ _
    have b : Γ ⊢[PRAAx] twistSum q F R S d L z s U zero ≐ jetZero q F (wordLength d L) :=
      jet_sum_zero _ _ _ _ _
    exact ((word_euler_congr _ _ _ _ a).eqTrans (word_euler_unit _ _ _ _ _ _ (le_trans Common.one_le_two hq))).eqTrans
      ((jet_mul_congr _ _ _ _ _ a b).eqTrans (jet_mul_zero _ _ _ _ _ _)).eqSymm
  · ipra_step [ih] with [hq,hF,hR,hA,hU,fixed,row] using [subst_wordEuler,subst_jetMul,subst_wordLength,
      subst_twistNorm,subst_twistSum,subst_logEuler,subst_jetSupport,subst_jetUnit,pw]
    ipra_scope i sh Δ shifting [q,F,R,S,d,L,z,s,A,U]
    have a := twist_norm_succ (Γ := Δ) q' F' R' S' d' L' z' s' A' i
    have b := twist_sum_succ (Γ := Δ) q' F' R' S' d' L' z' s' U' i
    refine (word_euler_congr _ _ _ _ a).eqTrans (Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ a b).eqSymm)
    exact log_euler_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
      (twist_norm_support q' F' R' S' d' L' z' s' A' i hA)
      (twist_orbit_support q' F' R' S' d' L' z' s' A' i hA)
      ih (log_euler_orbit q' F' R' S' d' L' z' s' A' U' i hq hF hR hA hU fixed row)

#print axioms log_euler_norm

end LeanProofs.IPRA.Algebra.FiniteSeries
