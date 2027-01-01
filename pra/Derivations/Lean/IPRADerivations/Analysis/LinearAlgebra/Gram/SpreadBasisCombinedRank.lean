import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-! # Rank of the second block of a column family

Right multiplication by the last s columns of the identity recovers
the second block up to recoding. This gives a rank bound even when
the auxiliary columns span only a proper subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianColumnTransfer (agrees mapped)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape rank_right_map_le)
open GaussianRationalRowElimination (shape)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq recode_canonical)
open SpreadCodedMatrixAlgebra (matId subst_matId rightMap_id_right_at)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def suffixBody : PTm 3 :=
  cell (sndT (var 2)) (var 0) (fstT (var 2) + var 1)

private def suffixSelector (m s : PTm n) :=
  table suffixBody (m+s) s (pairT m (matId (m+s)))

private theorem suffix_column (m s j : PTm n) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] agrees (suffixSelector m s) (matId (m+s)) (m+s) j (m+j) := by
  unfold agrees
  ipra_enter [hi] with [hj] using [suffixSelector,subst_table,subst_matId,subst_cell,subst_pairT]
  ipra_table hi hj [suffixBody,subst_cell]

private theorem suffix_read (A B v m s i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (rightMap (combined A B v m s) (suffixSelector m s) v (m+s) s) i j ≐
      recode (cell B i j) := by
  have h : Γ ⊢[PRAAx] lt (m+j) (m+s) := by ipra_le sl hj
  have cols := mapped (b := v) (combined A B v m s) (suffix_column m s j hj) hj h
  ipra_specialize cols at i as e with [hi] using [agrees]
  exact e.eqTrans ((rightMap_id_right_at _ _ _ _ _ hi h).eqTrans
    (recode_congr (second_at A B v m s i j hi hj)))

theorem rank_le_combined (A B v m s : PTm n) (hb : Γ ⊢[PRAAx] shape B v s) :
    Γ ⊢[PRAAx] le (rank B v s) (rank (combined A B v m s) v (m+s)) := by
  have e : Γ ⊢[PRAAx] rank (rightMap (combined A B v m s) (suffixSelector m s) v (m+s) s) v s ≐
      rank B v s := by
    refine matching_rank _ _ _ _ (right_map_shape _ _ _ _ _) hb ?_
    unfold coefficientAgreement equalRow
    ipra_enter [hi,hj] using [subst_recode,subst_cell,subst_rightMap,subst_combined,
      suffixSelector,subst_table,subst_matId,subst_pairT]
    ipra_scope [i,j] _ _ shifting [A,B,v,m,s]
    exact (recode_congr (suffix_read A' B' v' m' s' i j hi hj)).eqTrans
      (recode_eq _ (recode_canonical _))
  exact le_congr e (.eqRefl _) (rank_right_map_le _ _ _ _ _ (combined_shape _ _ _ _ _))

#print axioms rank_le_combined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
