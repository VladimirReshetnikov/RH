import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianIntegerParts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortCell

/-! The reference filling sends each supplementary column to a column
of the increasing polynomial table. The forward certificate suffices,
so the bound on the product is independent of the code of the filling. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open SourceCoefficientReductionSearch (searchResult)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCoefficientCertificate (certificateBit certificate_reflect integerTable
  integer_at subst_integerTable)
open TerminalReferenceGram (count selected literal literal_at subst_count subst_selected subst_literal)
open TerminalWeylCoefficientSplit (agreement_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem literal_dot (Z B b k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] scalarDot (matrix (literal Z b k) b k) B k i j ≐
      scalarDot (integerTable Z b k) B k i j := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi] using [subst_scalarData,subst_matrix,subst_literal,subst_integerTable]
  have e := (literal_at (Syn.shift Z) _ _ _ _ hi ht).eqTrans (integer_at _ _ _ _ _ hi ht).eqSymm
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem literal_expansion (U Z M B b k s i j : PTm n)
    (h : Γ ⊢[PRAAx] certificateBit U Z M B b k s ≐ one)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] recode (cell (rightMap (matrix (literal Z b k) b k) B b k s) i j) ≐
      recode (cell M i j) := by
  have a := ((certificate_reflect _ _ _ _ _ _ _).iffMp h).andE₂
  refine (recode_congr ?_).eqTrans (agreement_at _ _ _ _ _ _ a hi hj)
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((literal_dot Z B b k i j hi).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

variable (D d : PTm n)

def increasing := coefficientTable (increasingPolynomials D d) (diagramRadix D d) d
  (retainedFillingCount D d) (horizon D d)

def expanded := rightMap (matrix (selected D d) (retainedFillingCount D d) (count D d))
  (coefficients D d) (retainedFillingCount D d) (count D d) (width D d)

ipra_subst increasing [subst_coefficientTable,subst_increasingPolynomials,subst_diagramRadix,
  subst_retainedFillingCount,subst_horizon]
ipra_subst expanded [GaussianRationalRightMapRank.subst_rightMap,subst_matrix,subst_selected,
  subst_retainedFillingCount,subst_count,subst_coefficients,subst_width]

theorem expansion (i j : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j (width D d)) :
    Γ ⊢[PRAAx] recode (cell (expanded D d) i j) ≐ recode (cell (increasing D d) i j) :=
  literal_expansion _ _ (increasing D d) (coefficients D d) _ (count D d) _ _ _ hs.andE₂.andE₂ hi hj

#print axioms literal_dot
#print axioms literal_expansion
#print axioms expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
