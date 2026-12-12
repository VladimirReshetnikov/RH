import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageNames

/-! The cardinality of any filtered subset of the split group
is at most the product of the cardinalities of its projections.
Apply this to the actual tally of each dual restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)
open LeanProofs.IPRA.Pigeonhole (pigeonhole)
open LeanProofs.IPRA.Foundations.BoundedReflection (all_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

theorem count (K : PTm 2) (p N s V d u : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let z := source p N s V d u
    Γ ⊢[PRAAx] le (total K z) (room K s z) := by
  intro z
  ipra_cases (lt_or_le (room K s z) (total K z)) as [big,ok] with [f]
  · have first := picked K z zero (lt_of_le_of_lt (zero_le _) big)
    have small := code_bound K s z _ (width_pos _ _ _ _ _ _ f.andE₁) first.andE₁
    have pos := lt_of_le_of_lt (zero_le _) small
    ipra_obtain ⟨hi,hj,eq⟩ := pigeonhole (labels_bounded K s z pos)
    have valid := lt_of_le_of_lt hj big
    have same := distinct_labels K p N s V d u _ _ f (lt_of_lt_of_le hi (le_of_lt valid)) valid eq
    exact lt_irrefl _ _ (lt_congr same (.eqRefl _) hi)
  · exact ok

theorem bit_cases (A L X : PTm 2) (V d g w : PTm n) :
    let b := inst2 (testBody A L X) g (pairT d (pairT V w))
    Γ ⊢[PRAAx] b ≐ zero ⋎ b ≐ one := by
  dsimp only
  ipra_rw [test_at] using [subst_accepted]
  exact all_cases _ _ _

theorem exact_tally (A L X : PTm 2) (p N s V d u : PTm n) :
    Γ ⊢[PRAAx] inst2 (tally A L X) d (pairT V (data p N s u)) ≐
      total (testBody A L X) (source p N s V d u) := by
  refine (tally_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold total
  ipra_rw [source_size] using [subst_size,subst_survivors]
  unfold size Foundations.FilteredEnumeration.rank source
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hg] using [subst_data]
  rw [inst2_sgB]
  ipra_scope g sh Δ shifting [p,N,s,V,d,u]
  ipra_cases (bit_cases (Γ := Δ) A L X V' d' g (data p' N' s' u')) as [miss,hit]
  · exact miss.eqTrans (sg_of_zero miss).eqSymm
  · exact hit.eqTrans (sg_of_ne (nz_of_one hit)).eqSymm

theorem tally_product (A L X : PTm 2) (p N s V d u : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let w := pairT V (data p N s u)
    Γ ⊢[PRAAx] le (inst2 (tally A L X) d w)
      (ap2 (prodF (sizes (testBody A L X))) s (pairT d w)) :=
  le_congr (exact_tally _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (count _ _ _ _ _ _ _ f)

#print axioms count
#print axioms exact_tally
#print axioms tally_product

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
