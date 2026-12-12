import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutIndex

/-! A group index is in the support exactly when its extracted
word survives the reconstruction check. Both directions use
the original normalized group order. -/

set_option autoImplicit false
set_option maxHeartbeats 202000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lookup_group (D : PTm 3) (E : PTm 2) (p N s m B z g : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let w := layoutData p N s m B z
    let i := inst2 (reverseIndex D E) g w
    (Γ ⊢[PRAAx] lt i (pw p m)) → (Γ ⊢[PRAAx] inst2 (indices (matrixCode D)) i w ≐ g) := by
  intro w i hi
  have e := reverse_index (Γ := Γ) D E p N s m B z g
  have a := image_locate D E p N s m z (groupWord p N s g) (lt_congr e (.eqRefl _) hi)
  refine (forward_index _ _ _ _ _ _ _ _).eqTrans ?_
  exact (rank_congr _ _ _ ((layout_image_congr _ _ _ _ _ e).eqTrans a)).eqTrans (rank_word _ _ _ _ f hg)

theorem layout_slots (D : PTm 3) (E : PTm 2) (p N s m B z : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (t : Γ ⊢[PRAAx] triangular D N s m z)
    (h : Γ ⊢[PRAAx] addresses D E N s m z) :
    Γ ⊢[PRAAx] slots (indices (matrixCode D)) (reverseIndex D E) (pw p m) (survivors p N s)
      (layoutData p N s m B z) := by
  unfold slots
  refine .andI ?_ ?_
  · ipra_enter [hi] with [f,t,h] using [subst_field,subst_triangular,subst_addresses,subst_survivors,
      subst_layoutData]
    exact group_lookup _ _ _ _ _ _ _ _ _ f t h hi
  · ipra_enter [hg,hi] with [f] using [subst_field,subst_survivors,subst_layoutData]
    exact lookup_group _ _ _ _ _ _ _ _ _ f hg hi

#print axioms lookup_group
#print axioms layout_slots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
