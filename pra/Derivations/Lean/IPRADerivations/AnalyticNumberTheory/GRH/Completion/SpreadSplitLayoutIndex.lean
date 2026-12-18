import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLayoutInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutPrograms

/-! Read the forward and reverse indices on the normalized list
of group elements. The off-support marker is exactly the size
of the word interval. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def layoutData (p N s m B z : PTm n) := data p N s (payload p N s m B z)

def reverseIndex (D : PTm 3) (E : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT (fstT a)
  let N := sndT (fstT a)
  let s := sndT a
  let w := sndT (var 1)
  let m := sndT (fstT w)
  let z := sndT (sndT (sndT w))
  locate D E p N s m z (groupWord p N s (var 0))

ipra_subst layoutData

theorem forward_index (D : PTm 3) (p N s m B z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (indices (matrixCode D)) i (layoutData p N s m B z) ≐
      groupRank p N s (image D p N s z i) := by
  refine (index_at _ _ _ _ _ _).eqTrans ?_
  ipra_rw [matrix_code] using [subst_affineRank]

theorem reverse_index (D : PTm 3) (E : PTm 2) (p N s m B z g : PTm n) :
    Γ ⊢[PRAAx] inst2 (reverseIndex D E) g (layoutData p N s m B z) ≐
      locate D E p N s m z (groupWord p N s g) := by
  unfold layoutData data parameters payload radixData
  ipra_eval [reverseIndex,subst_locate,subst_groupWord]

theorem group_lookup (D : PTm 3) (E : PTm 2) (p N s m B z i : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (t : Γ ⊢[PRAAx] triangular D N s m z)
    (h : Γ ⊢[PRAAx] addresses D E N s m z) (hi : Γ ⊢[PRAAx] lt i (pw p m)) :
    let w := layoutData p N s m B z
    let g := inst2 (indices (matrixCode D)) i w
    Γ ⊢[PRAAx] lt g (survivors p N s) ⋏ inst2 (reverseIndex D E) g w ≐ i := by
  intro w g
  have a := layout_belongs _ _ _ _ _ _ _ f t hi
  have e := forward_index (Γ := Γ) D p N s m B z i
  have read := word_rank p N s (image D p N s z i) f a
  refine .andI (lt_congr e.eqSymm (.eqRefl _) read.andE₁) ?_
  refine (reverse_index _ _ _ _ _ _ _ _ _).eqTrans ?_
  have back := (word_congr _ _ _ e).eqTrans read.andE₂
  ipra_rw [back] using [subst_locate]
  exact locate_image _ _ _ _ _ _ _ _ f.andE₁ h hi

#print axioms forward_index
#print axioms reverse_index
#print axioms group_lookup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
