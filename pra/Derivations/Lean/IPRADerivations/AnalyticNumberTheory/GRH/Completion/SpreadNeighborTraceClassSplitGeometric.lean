import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRoot

/-! # Geometric cancellation on a nonzero split-root frequency

Use the order of the split root to verify the hypotheses of the
prime-square geometric sum identity. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
export ModularArithmetic.GeometricResidues
  (powers series subst_series series_succ telescoping gap vanishing series_same series_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q d i F : PTm n}

theorem divisor_base (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] q ≐ d*F) (hi : Γ ⊢[PRAAx] lt i F)
    (nz : Γ ⊢[PRAAx] neg (i ≐ zero)) :
    Γ ⊢[PRAAx] rem (series (wave p q (d*i)) F) (p*p) ≐ zero := by
  have u := le_trans Common.one_le_two hp.andE₁
  have v := Common.pos_of_one_le (Common.one_le_mul p p u u)
  have a := lt_congr (.eqRefl _) h.eqSymm (Order.mul_lt_mul_left hd hi)
  have g := OrderTactics.one_le_of_ne_zero (generator_spec hp).andE₂
  have z := pw_one_le (pw_one_le (pw_one_le g p) (stride p q)) (d*i)
  refine vanishing hp z ?_ ?_
  · refine .impI (nz.wk.impE (Common.mul_cancel_eq (Common.pos_of_one_le hd.wk) ?_))
    refine (distinct hp.wk hq.wk ap.wk a.wk (i := d*i) (j := zero) hq.wk ?_).eqTrans (mul_zero _).eqSymm
    exact Prf.hyp0.eqTrans (congrAp2 remF (pw_zero _).eqSymm (.eqRefl _))
  · unfold wave
    have l : Γ ⊢[PRAAx] d*i*F ≐ q*i := by ipra_lc -𝔞 i*natEq h
    ipra_rw [pw_pow,l,← pw_pow]
    exact (Order.pw_rem_congr v (period hp hq ap) i).eqTrans (congrAp2 remF (Order.pw_one_base _) (.eqRefl _))

#print axioms divisor_base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
