import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortExpand

/-! A per-word contribution is bounded by the incoming coefficient
cap. Only the count of retained words enters the new cap. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (column columnBody column_entry columnFirst column_sum_at)
open GaussianRationalHorner (qzero qmul_canonical canonical_congr)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open LeanProofs.IPRA.Analysis.GaussianRationalSingleTerm (othersZero sum_single)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (P N A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ N)) ⟶
    bounded (exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0)) (Syn.shift A) one)

ipra_subst cap [subst_up_shift']

theorem at_degree (P N A i : PTm n) (h : Γ ⊢[PRAAx] cap P N A)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient P N i) A one := by
  ipra_elim h at i with [hi] using [cap]

theorem single_word (P N E b m e t : PTm n) :
    let p := pairT t (packet P N E b m e)
    let u := place E b m e t
    Γ ⊢[PRAAx] othersZero (columnBody body) (succ N) u p := by
  intro p u
  unfold othersZero p u
  ipra_enter [_hi,diff] using [subst_packet,subst_place]
  rw [← GaussianRationalFubini.column_body_at]
  ipra_scope i sh Δ shifting [P,N,E,b,m,e,t]
  exact (column_entry body i t' (packet P' N' E' b' m' e')).eqTrans
    ((body_at P' N' E' b' m' e' i t').eqTrans (away _ _ _ _ _ _ _ _ diff))

theorem word_bound (P N E b m e t A : PTm n) (h : Γ ⊢[PRAAx] cap P N A) :
    Γ ⊢[PRAAx] bounded (column body t (succ N) (packet P N E b m e)) A one := by
  let u := place E b m e t
  ipra_cases lt_or_le (place E b m e t) (succ N) as [inside,out] with [h]
  · have term := (column_entry (Γ := lt u (succ N) :: Γ) body u t (packet P N E b m e)).eqTrans (body_at P N E b m e u t)
    have s := sum_single _ _ _ _ inside (single_word P N E b m e t)
      (canonical_congr term (qmul_canonical _ _))
    exact bound_congr (s.eqTrans term).eqSymm (.eqRefl _) (.eqRefl _)
      (piece_bound _ _ _ _ _ _ _ _ _ (at_degree P N A u h inside))
  · refine bound_congr (Prf.eqSymm ?_) (.eqRefl _) (.eqRefl _) (zero_bound A)
    unfold column
    ipra_qsum_zero [hi] with [out] using [subst_packet,subst_place]
    ipra_scope i sh Δ shifting [P,N,E,b,m,e,t]
    exact (body_at P' N' E' b' m' e' i t').eqTrans
      (away _ _ _ _ _ _ _ _ (Common.ne_of_lt (lt_of_lt_of_le hi out)))

theorem all_words (P N E b m e A : PTm n) (h : Γ ⊢[PRAAx] cap P N A) :
    Γ ⊢[PRAAx] bounded (columnFirst body (succ N) (count m) (packet P N E b m e))
      (count m*A) one := by
  unfold columnFirst
  refine QSumTactics.qsum_bounded _ _ _ _ _ (le_refl _) ?_
  ipra_enter [_ht] with [h] using [subst_cap,subst_packet,subst_count,subst_bounded]
  rw [← GaussianRationalFubini.column_sum_body_at]
  ipra_scope t sh Δ shifting [P,N,E,b,m,e,A]
  exact bound_congr (column_sum_at body t (succ N') (packet P' N' E' b' m' e')).eqSymm
    (.eqRefl _) (.eqRefl _) (word_bound _ _ _ _ _ _ _ _ h)

#print axioms at_degree
#print axioms single_word
#print axioms word_bound
#print axioms all_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
