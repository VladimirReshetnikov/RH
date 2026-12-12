import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSpecialization

/-! Lift a comparison of scalar coefficients after monic reduction
to all columns of the multiplication matrices. No assertion of
separability or existence of field embeddings is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicNormMultiplication (productRemainder product_remainder_matrix_cell)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values)
open GaussianPolynomialMonicHornerReduction (stage_shape)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalMonicReduction (reducedRemainder subst_reducedRemainder)
open GaussianRationalRightMapRank (right_map_cell)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedMatrix (same sameRow mul subst_mul)
open private compare_source_cells from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agrees (A B m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))

ipra_subst agrees [subst_entry,Syn.subst_shift,Syn.shift_subst]

def reducedPair (F A B m : PTm n) :=
  reducedRemainder (polynomial F m) (convolution A B m) m (pred m+pred m)

ipra_subst reducedPair [subst_reducedRemainder,subst_convolution,subst_polynomial]

private theorem paired_cell (F X G H m i j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (read : Γ ⊢[PRAAx] agrees (reducedPair F (scalarRows G m) (scalarRows H m) m) (scalarRows X m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action F X m) i j ≐ cell (mul (action F G m) (action F H m) m) i j := by
  let P := matrix F m one
  let A := matrix G m one
  let B := matrix H m one
  let C := productRemainder P A B m zero zero zero
  let z : PTm n := embed scalarZero
  have hf := embedded_row_shape (Γ := Γ) F m zero
  have hg := embedded_row_shape (Γ := Γ) G m zero
  have hh := embedded_row_shape (Γ := Γ) H m zero
  have e : Γ ⊢[PRAAx] values C m z ≐ reducedPair F (scalarRows G m) (scalarRows H m) m :=
    specialized P A B m z hm hf hg hh
  ipra_rw [e.eqSymm] at read using [subst_agrees]
  have a := compare_source_cells P C (matrix X m one) m _ zero z i j hm hf
    (stage_shape _ _ _ _ _ _) (embedded_row_shape X m zero) read hi hj
  have b := product_remainder_matrix_cell P A B m zero zero zero z i j hm hf hg hh hi hj
  exact a.eqSymm.eqTrans (b.eqTrans ((product_lookup _ _ _ _ _ hi hj).eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))

theorem paired_of_coefficients (F X G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (read : Γ ⊢[PRAAx] agrees (reducedPair F (scalarRows G m) (scalarRows H m) m) (scalarRows X m) m) :
    Γ ⊢[PRAAx] paired F X G H m := by
  unfold paired same sameRow
  ipra_enter [hi,hj] with [hm,read] using [subst_agrees,subst_reducedPair,subst_scalarRows,subst_mul,subst_action]
  exact paired_cell _ _ _ _ _ _ _ hm read hi hj

#print axioms paired_of_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
