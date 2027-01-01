import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionVector
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedGramLift

/-! # Squared norm of the flag vector after a block insertion

Extending the initial selectors gives the initial selectors of the
larger diagram. The same minor identity as for the pullback therefore
computes the squared norm, with the weight evaluated on Gram inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions byGroup subst_byGroup
  byGroup_at initialFilling subst_initialFilling initialFilling_at initialFilling_valid
  columns vector vector_gram_at subst_value grams subst_grams grams_at)
open GaussianFillingBlocks (tag groups subst_groups)
open GaussianInitialSelectors (subst_initialRows)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianSignedGram (gram_scale)
open GaussianSignedGramLift (same_one)
open SpreadCodedMatrixAlgebra (matScale matScale_at)
open SpreadMatrixTrace (right_map_code chain)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B r s : PTm n}

theorem extend_initial (a : Γ ⊢[PRAAx] aligned D E M W B) :
    let d := M*W
    Γ ⊢[PRAAx] extend E (initialFilling D d) d W B ≐ initialFilling E d := by
  dsimp only
  refine packed_vectors_eq_of_entries (M*W) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [ht] with [a] using [subst_aligned,subst_extend,subst_initialFilling]
  ipra_scope t sh Δ shifting [D,E,M,W,B]
  refine Prf.eqTrans ?_ (initialFilling_at _ ht).eqSymm
  ipra_cases (lt_or_le (rem t W') B') as [front,copy] with [a,ht]
  · exact initial_column _ _ ht front
  · have old := backward a ht copy
    refine ipra_chain [shifted_column _ _ ht copy,initialFilling_at _ old.andE₁,?_]
    ipra_rw [old.andE₂.andE₁] using [subst_initialRows]

theorem group_grams (X : PTm n)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W) :
    let d := M*W
    Γ ⊢[PRAAx] grams D (byGroup tag X d W) d ≐ byGroup tag (gramInputs X r M) d W := by
  dsimp only
  refine packed_vectors_eq_of_entries (M*W) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [ht] with [src] using [subst_assignedDimensions,subst_groups,subst_grams,
    subst_byGroup,subst_gramInputs]
  ipra_scope t sh Δ shifting [D,X,M,W,r]
  refine ipra_chain [grams_at _ _ ht,?_,← gramInputs_at X' r' (quotient_lt ht),
    ← byGroup_at tag _ W' ht]
  ipra_rw [group_dimension src ht,byGroup_at tag X' W' ht] using [subst_gram]

theorem extension_gram (X : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D (M*W)) (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fd : Γ ⊢[PRAAx] fits D (M*W)) (a : Γ ⊢[PRAAx] aligned D E M W B)
    (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (tgt : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s)
    (cd : Γ ⊢[PRAAx] columns D (M*W) ≐ initialFilling D (M*W))
    (ce : Γ ⊢[PRAAx] columns E (M*W) ≐ initialFilling E (M*W)) :
    let d := M*W
    let m := retainedFillingCount E d
    let k := retainedFillingCount D d
    let Y := byGroup tag (padInputs X r M) d W
    let Z := vector D (byGroup tag X d W) d
    Γ ⊢[PRAAx] gram (matScale (weight X r M W B) Z k one) k one ≐ gram (vector E Y d) m one := by
  intro d m k Y Z
  have upper := vector_gram_at Y he
  have lower := vector_gram_at (byGroup tag X d W) hd
  ipra_rw [ce] at upper using [subst_value]
  ipra_rw [cd,group_grams X src] at lower using [subst_value]
  have val := shifted_value (initialFilling_valid fd) fd a full src tgt h (gram_corners X tgt h)
  ipra_rw [extend_initial a] at val using [subst_value]
  apply right_map_code
  refine chain (gram_scale _ _ _ _) (same_one ?_)
  exact ipra_chain [matScale_at _ _ _ _ _ _ (le_refl one) (le_refl one),
    qmul_congr (weight_gram X r M W B).eqSymm lower,← val,← upper]

#print axioms extend_initial
#print axioms group_grams
#print axioms extension_gram

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
