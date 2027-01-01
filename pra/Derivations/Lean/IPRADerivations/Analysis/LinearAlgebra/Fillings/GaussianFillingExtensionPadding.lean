import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingShiftedSlots
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionWeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianZeroPadding

/-! # Extending grouped inputs by zeros

The original matrices occupy the leading squares of all their slots.
Extending the ambient dimension also preserves those squares in the
Gram matrices because every extra summand vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient_lt quotient_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList subst_sameCells)
open GaussianFillingAction (byGroup byGroup_at subst_byGroup grams grams_at subst_grams
  assignedDimensions subst_assignedDimensions)
open GaussianFillingBlocks (tag groups subst_groups)
open GaussianZeroPadding (pad subst_pad pad_at gram_pad)
open SpreadOrthogonalProjector (subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E M W r s p t : PTm n}

private def padBody : PTm 2 :=
  pad (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def padInputs (X r M : PTm n) := sequence padBody M (pairT X r)

ipra_subst padInputs

theorem padInputs_at (X r : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (padInputs X r M) p ≐ pad (entry X p) r := by
  ipra_seq hp [padBody,subst_pad,subst_entry]

theorem pad_group_at (X r : PTm n) (ht : Γ ⊢[PRAAx] lt t (M*W)) :
    Γ ⊢[PRAAx] entry (byGroup tag (padInputs X r M) (M*W) W) t ≐ pad (entry X (quo t W)) r := by
  have eq := (byGroup_at tag _ _ ht).eqTrans (padInputs_at X r (quotient_lt ht))
  rw [quotient_at] at eq
  exact eq

theorem pad_corners (X r M W : PTm n) :
    Γ ⊢[PRAAx] corners (byGroup tag (padInputs X r M) (M*W) W) X r M W := by
  unfold corners
  ipra_enter [ht] using [subst_sameCells,subst_entry,subst_byGroup,subst_padInputs,quo]
  ipra_scope _ _ _ shifting [X,r]
  ipra_rw [pad_group_at X' r' ht] using [subst_sameCells]
  unfold sameCells sameList
  ipra_enter [hi,hj] using [subst_entry,subst_pad,quo]
  exact pad_at _ hi hj

theorem gram_corners (X : PTm n)
    (a : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] corners (grams E (byGroup tag (padInputs X r M) (M*W) W) (M*W))
      (gramInputs X r M) r M W := by
  unfold corners
  ipra_enter [ht] with [a,h] using [subst_sameCells,subst_entry,subst_byGroup,subst_padInputs,
    subst_grams,subst_gramInputs,subst_assignedDimensions,subst_groups,quo]
  ipra_scope _ _ _ shifting [X,r,M,W,E]
  have hp := quotient_lt ht
  rw [quotient_at] at hp
  ipra_rw [grams_at E' (byGroup tag (padInputs X' r' M') (M'*W') W') ht,
    group_dimension a ht,pad_group_at X' r' ht,gramInputs_at X' r' hp] using
    [subst_sameCells,subst_gram]
  unfold sameCells sameList
  ipra_enter [hi,hj] with [h] using [subst_entry,subst_gram,subst_pad,quo]
  exact gram_pad _ h hi hj

#print axioms subst_padInputs
#print axioms padInputs_at
#print axioms pad_group_at
#print axioms pad_corners
#print axioms gram_corners

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
