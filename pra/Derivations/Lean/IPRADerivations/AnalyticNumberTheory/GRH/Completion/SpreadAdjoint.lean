import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramZeroPivot
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-! Literal adjoints and products of Gaussian rational tables. The
constant unit weight allows use of the existing weighted Gram pivot
theorem, including on a single column of a non-square matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add)
open GaussianRationalConjugation (point point_add point_mul point_congr point_zero point_canonical
  point_involution_canonical)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalNaturalScale (natScale_as_product natScale_one_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode recode_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open TerminalRowWeightedGram (weightedAdjoint weightedGram weighted_adjoint_at
  subst_weightedAdjoint subst_weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjoint (A M N : PTm n) := weightedAdjoint one A M N zero

def gram (A M N : PTm n) := weightedGram one A M N zero

ipra_subst adjoint
ipra_subst gram

theorem adjoint_at (A M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (adjoint A M N) j i ≐ point (cell A i j) := by
  have e := weighted_adjoint_at one A M N zero hj hi
  rw [show inst2 (one : PTm 2) i zero = one by simp [inst2]] at e
  exact e.eqTrans ((natScale_as_product one _).eqSymm.eqTrans (natScale_one_canonical _ (point_canonical _)))

theorem involution (q : PTm n) : Γ ⊢[PRAAx] point (point q) ≐ recode q := by
  have e : Γ ⊢[PRAAx] point (recode q) ≐ point q :=
    (point_add qzero q).eqTrans ((qadd_congr point_zero (.eqRefl _)).eqTrans (qzero_add _ (point_canonical _)))
  exact (point_congr e.eqSymm).eqTrans (point_involution_canonical _ (recode_canonical _))

theorem gram_zero (A M i : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (h : Γ ⊢[PRAAx] cell (gram A M one) zero zero ≐ qzero) :
    Γ ⊢[PRAAx] recode (cell A i zero) ≐ qzero := by
  have h1 : Γ ⊢[PRAAx] lt zero one := le_refl one
  have e := TerminalRowGramZeroPivot.zero_pivot_adjoint_at one A M one zero i h1 hi h
  exact (involution _).eqSymm.eqTrans ((point_congr
    ((adjoint_at A M one i zero hi h1).eqSymm.eqTrans e)).eqTrans point_zero)

theorem conjugate_product (A B M N K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] point (cell (rightMap A B M N K) i j) ≐
      cell (rightMap (adjoint B N K) (adjoint A M N) K N M) j i := by
  refine (point_congr (right_map_cell A B M N K i j hi hj)).eqTrans
    ((point_sum scalarBody N (scalarData A B i j)).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hj hi).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hj] using [subst_scalarData,subst_adjoint]
  rw [point_body_at]
  exact (point_congr (scalar_body_at _ _ _ _ _)).eqTrans ((point_mul _ _).eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_congr (adjoint_at _ _ _ _ _ ht hj).eqSymm
      (adjoint_at _ _ _ _ _ hi ht).eqSymm).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)))

#print axioms gram_zero
#print axioms conjugate_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector
