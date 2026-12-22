import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicLogarithmPower
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics

/-! The logarithm of a finite product of powers at the exact arithmetic
mesh. The common multiplicity is factored out of the two natural sums.
Only rows that carry mass need to lie inside the factorial horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radius_congr)
open GaussianHarmonicIntervalPower (interval_index_congr)
open GaussianRationalDistanceOrder (distance_congr)
open TerminalHarmonicRow (close covered weight subst_close subst_covered)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (f e : PTm 2) (M L m N x z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ pw (var 0) (Syn.shift m*inst2 e (var 0) (Syn.shift z)) ⋏
    covered (Syn.shift M) (Syn.shift L) (var 0) (Syn.shift m*inst2 e (var 0) (Syn.shift z)))

private theorem change_terms {M L P A E P' A' E' : PTm n}
    (hp : Γ ⊢[PRAAx] P' ≐ P) (ha : Γ ⊢[PRAAx] A' ≐ A) (he : Γ ⊢[PRAAx] E' ≐ E)
    (h : Γ ⊢[PRAAx] close M L P A E) :
    Γ ⊢[PRAAx] close M L P' A' E' :=
  .andI (le_congr (.eqRefl _) hp.eqSymm h.andE₁)
    (distance_congr (interval_index_congr hp.eqSymm (.eqRefl _))
      (radius_congr ha.eqSymm (.eqRefl _)) (congrMul (.eqRefl _) he.eqSymm) (.eqRefl _) h.andE₂)

private theorem advance (f e : PTm 2) (M L m i x z : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] close M L (ap2 (prodF f) i x) (m*amount e M L i z) (m*mass e i z))
    (row : Γ ⊢[PRAAx] inst2 f i x ≐ pw i (m*inst2 e i z) ⋏ covered M L i (m*inst2 e i z)) :
    Γ ⊢[PRAAx] close M L (ap2 (prodF f) (succ i) x)
      (m*amount e M L (succ i) z) (m*mass e (succ i) z) := by
  have add := (sum_succ (Γ := Γ) (body e) i (pairT z (pairT M L))).eqTrans
    (congrAdd (.eqRefl _) (body_at e M L i z))
  refine change_terms ((prod_succ f i x).eqTrans (congrMul (.eqRefl _) row.andE₁))
    ((congrMul (.eqRefl _) add).eqTrans ?_)
    ((congrMul (.eqRefl _) (sum_succ e i z)).eqTrans ?_)
    (TerminalHarmonicRow.step M L _ _ _ i _ hM h row.andE₂)
  · unfold weight amount
    ipra_ring
  · unfold mass inst2
    ipra_ring

theorem product (f e : PTm 2) (M L m N x z : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] rows f e M L m N x z) :
    Γ ⊢[PRAAx] close M L (ap2 (prodF f) N x) (m*amount e M L N z) (m*mass e N z) := by
  ipra_induct_upto N (by simp [close,GaussianRationalMetric.distanceBounded,
    GaussianRationalMetric.bounded,RationalArgmin.rationalLE,le_QF])
  · exact change_terms (prod_zero f x) (mul_eq_zero_of_right (sum_zero _ _))
      (mul_eq_zero_of_right (sum_zero _ _)) (TerminalHarmonicRow.initial M L hM)
  · ipra_step [ih,hi] with [hM]
    exact advance f e _ _ _ _ _ _ hM ih (h.allOpen.wk.wk.impE hi)

#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicProduct
