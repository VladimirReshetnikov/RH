import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicReindex

/-! # Every invertible packed matrix occurs in the tuple enumeration -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle (size frameTest)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (valid_of_belongs)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A : PTm n}

def frameTuple (p N A : PTm n) := Tuple.index p N one (matrix p N A)

ipra_subst frameTuple [Tuple.subst_index,subst_matrix]

theorem frameTuple_read (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one) :
    Γ ⊢[PRAAx] lt (frameTuple p N A) (Tuple.total p N one) ⋏ tupleWord p N (frameTuple p N A) ≐ A := by
  have v := valid_of_belongs hf.andE₁ hf.andE₂.andE₁
    (matrix_belongs hf (independent_of_frame hf.andE₁ (le_refl _) g))
  refine .andI (Tuple.index_lt hf.andE₁ v) ?_
  unfold tupleWord frameTuple
  ipra_rw [Tuple.code_index hf.andE₁ v] using [subst_code]
  exact code_matrix hf.andE₁ hf.andE₂.andE₁ ha

#print axioms frameTuple_read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
