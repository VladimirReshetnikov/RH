import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectionMap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedTrace

/-! # A rank factorization with explicit column indices and coordinates

The selector extracts a basis from W. Its metric left inverse gives
both the basis coordinates and the reconstruction of every original
column. No assumption on the rank of W is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis absorbIdx absorbCols_kernel_complement
  positivePivots_zero subst_absorbBasis subst_absorbIdx)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnSelector (G W a b r : PTm n) := selectionMap (absorbIdx G zero W a zero b) b r

def reader (G W a b r : PTm n) := metricLeft G (absorbBasis G zero W a zero b) a r

def coordinates (G W a b r : PTm n) := matMul (reader G W a b r) W r a b

ipra_subst columnSelector [subst_selectionMap,subst_absorbIdx]
ipra_subst reader [subst_metricLeft,subst_absorbBasis]
ipra_subst coordinates [subst_matMul,subst_reader]

theorem selected_factorization (G W a b : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G a) (pg : Γ ⊢[PRAAx] positivePivots G a) :
    let r := selectedRank G W a b
    let S := absorbBasis G zero W a zero b
    Γ ⊢[PRAAx] matEq (matMul W (columnSelector G W a b r) a b r) S a r ⋏
      matEq (matMul S (coordinates G W a b r) a r b) W a b ⋏
      matEq (matMul (reader G W a b r) S r a r) (identityMat r) r r := by
  intro r S
  let L := reader G W a b r
  have cols := select_prefix G W a b r sg pg (le_refl _)
  have pos := (absorbCols_kernel_complement G zero W a zero b sg pg (positivePivots_zero _)).andE₁
  have proj := (selected_projector G W a b sg pg).andE₂.andE₂
  have back := matEq_trans (matEq_symm (matMul_assoc S L W a r a b))
    (matEq_trans (matMul_congr_left W a a b (metric_right G S a r)) proj)
  exact .andI (selection_map S W a _ r b cols.andE₂)
    (.andI back (metric_left G S a r sg pos))

#print axioms selected_factorization

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
