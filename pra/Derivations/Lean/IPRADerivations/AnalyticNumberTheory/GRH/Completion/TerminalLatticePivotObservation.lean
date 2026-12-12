import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotReadback

/-! The first column alone suffices. Copy it to every slot to give
the integral matrix used by the inverse calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed embed_multiply embed_congr embed_zero embed_canonical)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (same sameRow lift mul symm trans compose refl lift_product subst_lift subst_same)
open TerminalIndexedRatio (clock subst_clock)
open TerminalLatticeSpan (generated subst_generated all_agree)
open TerminalLocalDiagonal (diagonal subst_diagonal)
open TerminalIndexSplit (scaleMatrix subst_scaleMatrix)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry subst_multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalMatrixProductDeterminant (product_cell)
open TerminalLocalRemainder (iterate shape subst_iterate)
open TerminalLocalCompanion (rows subst_rows)
open TerminalLatticeChart (cost left divide covered cancel integral_left left_eq divide_integral)
open TerminalIndexSplit (dilate dilate_lift integral_dilate)
open TerminalIndexedMatrix (assoc)
open TerminalIndexedColumn (first restrict join)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalPrimeValuation (value_ratio)
open TerminalLatticeChart (firstIntegral subst_firstIntegral)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalDeterminantPrimeIntegral (subst_integral)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def replicateBody : PTm 3 := cell (var 2) (var 0) zero
private def repeatFirst (A m : PTm n) := table replicateBody m m A
ipra_subst repeatFirst

private theorem repeat_at (A m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (repeatFirst A m) i j ≐ cell A i zero := by
  refine (table_lookup replicateBody m m A i j hi hj).eqTrans ?_
  ipra_eval [replicateBody]

private theorem repeat_integral (p A m : PTm n) (h : Γ ⊢[PRAAx] firstIntegral p A m) :
    Γ ⊢[PRAAx] integralMatrix p (repeatFirst A m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [h] using [subst_firstIntegral,subst_repeatFirst]
  ipra_scope [i,j] sh Δ shifting [A,m]
  ipra_specialize h at i as a with [hi] using [firstIntegral,subst_integral,subst_cell]
  exact TerminalLocalCoefficient.transfer _ (repeat_at A' m' i j hi hj) a

private theorem repeat_column (A m : PTm n) :
    Γ ⊢[PRAAx] first (lift A m) (lift (repeatFirst A m) m) m := by
  unfold first equal
  ipra_enter [hi] using [subst_lift,subst_repeatFirst]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (matrix_lookup _ _ _ _ _ hi hm).eqTrans ((embed_congr (repeat_at _ _ _ _ hi hm).eqSymm).eqTrans
    (matrix_lookup _ _ _ _ _ hi hm).eqSymm)

def sample (C X m j : PTm n) := product C (walk X (unit m) m j) m
ipra_subst sample

theorem observe (p F G X C m a b j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (hn : Γ ⊢[PRAAx] nonzero (cost C m)) (hc : Γ ⊢[PRAAx] integralMatrix p C m)
    (h : Γ ⊢[PRAAx] firstIntegral p (sample C X m j) m) :
    Γ ⊢[PRAAx] rows p (iterate F G m (clock p a b (loss p C m) j) j) m :=
  readback _ _ _ _ _ _ _ _ _ _ hp hm len hf hx hn hc (repeat_integral _ _ _ h)
    (join (restrict (symm (lift_product C (walk X (unit m) m j) m))) (repeat_column _ _))

#print axioms observe

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
