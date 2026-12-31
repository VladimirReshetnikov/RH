import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIntegerReadout

/-! # Integer readout before choosing the pivots

The translation pool can select a column of the full list of scalar
differences. Integrality and the Euclidean cap descend to this list
without needing linear independence. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (bound subst_differences)
open RationalIndependentColumns (columnCap column_cap_mul cap_metric_congr)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_symm matMul identityMat subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c k f h a z B s : PTm n}

def allColumns (S q c k f z B s : PTm n) :=
  matMul (unitReadout S q c k f z B) (shortSource S q c k f z B s) (readoutRows S q c f z B) s s

ipra_subst shortSource [subst_differences,subst_scalarMoves,subst_unitBasis]
ipra_subst allColumns [subst_matMul,subst_unitReadout,subst_shortSource,subst_readoutRows]

theorem source_simultaneous (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    Γ ⊢[PRAAx] simultaneous S q c k f z B s (shortSource S q c k f z B s) s := by
  unfold simultaneous
  ipra_enter [hp] with [data] using [subst_sourceConditions,subst_shortSource]
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,hk,hf,hh,rows,boxes,dim⟩
  exact (short_source_at hp hc ht hk hf hh rows boxes dim).andE₂.andE₂.andE₂

theorem all_columns (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    let b := readoutRows S q c f z B
    let Y := allColumns S q c k f z B s
    Γ ⊢[PRAAx] integerRect Y b s ⋏ columnCap (identityMat b) Y b s
      (bound (natCode (sourceBound k f h a)) f) := by
  have tests := source_simultaneous data
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,hk,hf,hh,rows,boxes,dim⟩
  have cap := (short_source_at PhiLower.prime_two hc ht hk hf hh rows boxes dim).andE₂.andE₂.andE₁
  have gram := matEq_symm (unit_gram k hc ht dim)
  exact .andI (integer_readout hc ht dim tests) (column_cap_mul (cap_metric_congr gram cap))

#print axioms subst_shortSource
#print axioms subst_allColumns
#print axioms source_simultaneous
#print axioms all_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
