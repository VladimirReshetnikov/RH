import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselLift
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-! Split off (k−1)! in the product of the m Bessel denominators.
The other factors occur, with equal multiplicity, in the mass ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselFactorials

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := fact (var 1+var 0)

def series (k m : PTm n) := ap2 (prodF body) m k

ipra_subst series

theorem body_at (k i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i k ≐ fact (k+i) := by
  ipra_eval [body,fact]

theorem positive (k m : PTm n) : Γ ⊢[PRAAx] le one (series k m) := by
  refine prod_one_le_bounded body k m ?_
  ipra_enter [hi]
  exact le_congr (.eqRefl _) (body_at _ _).eqSymm (Common.one_le_of_pos (fact_pos _))

theorem first (k m : PTm n) :
    Γ ⊢[PRAAx] series k (succ m) ≐ fact k*series (succ k) m := by
  have split := prod_split_at (Γ := Γ) body one m k
  have initial : Γ ⊢[PRAAx] series k one ≐ fact k := by
    unfold series
    ipra_rw [prod_succ,prod_zero,body_at,add_zero,one_mul] using [fact]
  have reindex : Γ ⊢[PRAAx] ap2 (prodF (offB body)) m (pairT one k) ≐ series (succ k) m := by
    refine prod_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    ipra_rw [inst2_offB_pair,body_at,body_at] using [fact]
    exact congrAp2 factF (by ipra_ring) (.eqRefl _)
  exact (congrAp2 (prodF body) (by ipra_ring : Γ ⊢[PRAAx] succ m ≐ one+m) (.eqRefl k)).eqTrans
    (split.eqTrans (congrMul initial reindex))

theorem split (k m : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] series (pred k) m ≐ fact (pred k)*series k (pred m) := by
  exact (congrAp2 (prodF body) (Common.pos_of_one_le hm) (.eqRefl _)).eqTrans
    ((first _ _).eqTrans (congrMul (.eqRefl _)
      (congrAp2 (prodF body) (.eqRefl _) (Common.pos_of_one_le hk).eqSymm)))

#print axioms split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselFactorials
