import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAdjoint

/-! Gram multiplication preserves the right kernel. This is derived
over the raw scalar codes, so the original coefficient vector does
not need a canonical encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalConjugation (point point_congr)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open GaussianRationalRowElimination (shape rowDot nullRows null_at subst_nullRows dot_body_at subst_dotData)
open GaussianRationalRankNullityCriterion (rank rank_bound full_count_null_zero zero_nonzero_absurd)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData scalarBody scalarData
  sum_zero_of_terms)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (x N : PTm n) := table (entry (var 2) (var 0)) N one x

ipra_subst column

theorem image_at (A M N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] cell (rightMap A (column x N) M N one) i zero ≐ rowDot A N x i := by
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_column,subst_scalarData,subst_dotData]
  have e := table_lookup (entry (var 2) (var 0)) _ one (Syn.shift x) (var 0) zero hj (le_refl one)
  simp only [subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.tail_cons,
    Matrix.head_cons] at e
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (dot_body_at _ _ _ _).eqSymm)

theorem square_image (A X M N : PTm n) :
    let Y := rightMap A X M N one
    Γ ⊢[PRAAx] cell (gram Y M one) zero zero ≐
      cell (rightMap (adjoint X N one) (rightMap (adjoint A M N) Y N M one) one N one) zero zero := by
  intro Y
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  let B := rightMap (adjoint X N one) (adjoint A M N) one N M
  refine (right_map_cell (adjoint Y M one) Y one M one zero zero h h).eqTrans
    (Prf.eqTrans ?_ ((right_map_cell B Y one M one zero zero h h).eqSymm.eqTrans
      (right_map_assoc_at _ _ _ _ _ _ _ _ _ h h)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [Y,B,subst_scalarData,subst_adjoint,subst_rightMap]
  have e := (adjoint_at _ _ _ _ _ hi h).eqTrans
    (conjugate_product (Syn.shift A) (Syn.shift X) _ (Syn.shift N) _ _ _ hi h)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem kernel_inclusion (A M N x : PTm n) (h : Γ ⊢[PRAAx] nullRows (gram A M N) N N x) :
    Γ ⊢[PRAAx] nullRows A M N x := by
  let X := column x N
  let Y := rightMap A X M N one
  have sq : Γ ⊢[PRAAx] cell (gram Y M one) zero zero ≐ qzero := by
    have h1 : Γ ⊢[PRAAx] lt zero one := le_refl one
    refine (square_image A X M N).eqTrans ((right_map_cell _ _ _ _ _ _ _ h1 h1).eqTrans ?_)
    refine sum_zero_of_terms scalarBody _ _ ?_
    ipra_enter [hi] with [h] using [X,subst_scalarData,subst_column,subst_adjoint,subst_rightMap,
      subst_gram,subst_nullRows]
    have e := (right_map_assoc_at (adjoint (Syn.shift A) (Syn.shift M) (Syn.shift N))
      (Syn.shift A) (column (Syn.shift x) (Syn.shift N)) _ _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
      ((image_at (gram (Syn.shift A) (Syn.shift M) (Syn.shift N)) _ _ (Syn.shift x) _ hi).eqTrans
        (null_at _ _ _ _ _ h hi))
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _))
  unfold nullRows
  ipra_enter [hi] with [sq] using [X,Y,subst_gram,subst_column,subst_rightMap,GaussianPolynomialDeterminantTerms.subst_cell]
  have e := image_at (Syn.shift A) _ (Syn.shift N) (Syn.shift x) _ hi
  exact (recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans
    ((recode_congr e.eqSymm).eqTrans (gram_zero _ _ _ hi sq))

theorem gram_rank (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] rank A M N ≐ N) : Γ ⊢[PRAAx] rank (gram A M N) N N ≐ N := by
  refine .orE (lt_or_eq_of_le (rank_bound _ _ _)) ?_ Prf.hyp0
  have bad := GaussianRationalAnnihilatorVector.vector_correct _ _ _
    (.andI (TerminalRowWeightedGram.weighted_gram_shape (Γ := Γ) one A M N zero).wk Prf.hyp0)
  exact .botE _ (zero_nonzero_absurd _ _ (full_count_null_zero _ _ _ _ hA.wk h.wk
    (kernel_inclusion A M N _ bad.andE₂.andE₂)) bad.andE₂.andE₁)

#print axioms gram_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector
