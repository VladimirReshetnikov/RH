import IPRADerivations.Algebra.FiniteSeries.TwistOrbit

/-! # Multiplicativity of a finite twist norm

Each iterate preserves the word mask, so the product law for the
twist applies at every index in the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.TraceInvariant (run_zero)
open LeanProofs.IPRA.Foundations.Iteration (orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_orbit_support (q F R S d L z s A i : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L)
      (twistOrbit q F R S d L z s A i) := by
  ipra_binduct i using [subst_jetSupport,subst_wordLength,subst_twistOrbit]
  · unfold twistOrbit
    ipra_rw [run_zero] using [subst_jetSupport]
    exact hA
  · ipra_step [ih] using [subst_jetSupport,subst_wordLength,subst_twistOrbit]
    ipra_rw [twist_orbit_succ] using [subst_jetSupport]
    exact word_twist_support _ _ _ _ _ _ _ _ _ ih

theorem twist_orbit_mul (q F R S d L z s A B i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B) :
    let N := wordLength d L
    let T := fun Y => twistOrbit q F R S d L z s Y i
    Γ ⊢[PRAAx] T (jetMul q F R S N A B) ≐ jetMul q F R S N (T A) (T B) := by
  dsimp only
  ipra_induct i using [subst_twistOrbit,subst_wordLength,subst_jetMul]
  · exact (run_zero _ _ _).eqTrans (jet_mul_congr _ _ _ _ _
      (run_zero _ _ _).eqSymm (run_zero _ _ _).eqSymm)
  · ipra_step [ih] with [hq,hF,hR,hA,hB] using
      [subst_twistOrbit,subst_jetSupport,subst_wordLength,subst_jetMul,pw]
    refine (twist_orbit_succ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (word_twist_congr _ _ _ _ _ _ _ _ ih).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _
      (twist_orbit_succ _ _ _ _ _ _ _ _ _ _) (twist_orbit_succ _ _ _ _ _ _ _ _ _ _)).eqSymm
    exact word_twist_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
      (twist_orbit_support _ _ _ _ _ _ _ _ _ _ hA) (twist_orbit_support _ _ _ _ _ _ _ _ _ _ hB)

theorem twist_norm_mul (q F R S d L z s A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B) :
    let N := wordLength d L
    let T := fun Y => twistNorm q F R S d L z s Y m
    Γ ⊢[PRAAx] T (jetMul q F R S N A B) ≐ jetMul q F R S N (T A) (T B) := by
  refine jet_product_mul _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hi] with [hq,hF,hR,hA,hB] using
    [subst_tripleData,subst_jetSupport,subst_wordLength,subst_jetMul,pw]
  refine (orbit_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ (orbit_at _ _ _ _) (orbit_at _ _ _ _)).eqSymm
  exact twist_orbit_mul _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA hB

#print axioms twist_orbit_support
#print axioms twist_orbit_mul
#print axioms twist_norm_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
