import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSampling

/-! # The square of the all-ones matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalRowSpan (columnData subst_columnData)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_one_left multiply_one_right rationalEq_of_eq rationalEq_trans rationalEq_recode)
open RationalFiniteSum (term termwiseEq subst_term sum_ext)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matTrace_id)
open RationalRowSampling (ones subst_ones)
open RationalRowSpanGaussianEmbedding (column_body_at columnBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

def allOnes (m : PTm n) := matMul (transpose (ones m) one m) (ones m) m one m

ipra_subst allOnes [subst_matMul,subst_transpose,subst_ones]

private theorem ones_at (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (ones m) i j ≐ scalarOne := by
  refine (table_lookup scalarOne one m zero i j hi hj).eqTrans ?_
  rw [subst_scalarOne]
  exact .eqRefl _

private theorem unit_product {A B k : PTm n} (hk : Γ ⊢[PRAAx] lt k m)
    (a : Γ ⊢[PRAAx] cell A i k ≐ scalarOne) (b : Γ ⊢[PRAAx] cell B k j ≐ scalarOne) :
    Γ ⊢[PRAAx] rationalEq (term columnBody k (columnData B (entry A i) j))
      (term diagSumBody k (identityMat m)) := by
  rw [show term diagSumBody k (identityMat m) = cell (identityMat m) k k from inst2_diagSumBody _ _]
  exact rationalEq_trans (rationalEq_of_eq ((column_body_at _ _ _ _).eqTrans
    ((multiply_congr a b).eqTrans (multiply_one_left _)))) (rationalEq_trans
      (rationalEq_recode _) (rationalEq_of_eq (identityMat_diag m k k hk hk (.eqRefl k)).eqSymm))

theorem allOnes_at (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (allOnes m) i j ≐ natCode one := by
  refine (matMul_cell (transpose (ones m) one m) (ones m) m one m i j hi hj).eqTrans ?_
  refine Prf.eqTrans ?_ (matTrace_id one)
  refine sum_ext columnBody diagSumBody one _ _ ?_
  unfold termwiseEq
  ipra_enter [hk] with [hi,hj] using [subst_rationalEq,subst_term,subst_columnData,subst_entry,
    subst_ones,subst_transpose,subst_identityMat]
  exact unit_product hk ((transpose_lookup _ _ _ _ _ hi hk).eqTrans (ones_at hk hi)) (ones_at hk hj)

theorem allOnes_square (m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (allOnes m) (allOnes m) m m m)
      (scaleMat (natCode m) (allOnes m) m m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_matMul,subst_allOnes,
    subst_scaleMat,subst_natCode]
  let m₂ := Syn.shift (Syn.shift m)
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (matTrace_id m₂)))) ?_
  · refine sum_ext columnBody diagSumBody _ _ _ ?_
    unfold termwiseEq
    ipra_enter [hk] with [hi,hj] using [subst_rationalEq,subst_term,subst_columnData,subst_entry,
      subst_allOnes,subst_identityMat]
    exact unit_product hk (allOnes_at hi hk) (allOnes_at hk hj)
  · exact RationalDivision.rationalEq_symm (rationalEq_trans (rationalEq_of_eq
      ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans ((multiply_congr (.eqRefl _) (allOnes_at hi hj)).eqTrans
        (multiply_one_right _)))) (rationalEq_recode _))

#print axioms allOnes_at
#print axioms allOnes_square

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
