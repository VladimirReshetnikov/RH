import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimNonzero

/-! The transformed q-cleared imaginary matrix has positive column
weight at every index of the selected prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap divide_clear subst_clearMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qzero ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same read chain post subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open SourceCoefficientReductionSignedScalar (subst_signed)
open RationalSupMetric (subst_numeratorOf)
open Ternary (subst_numOf)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalFiberVandermonde (subst_delta)
open Denominator (prime_pos)

open SpreadCodedTraceFamily (unrealify1_integer)

open Denominator (imag extract_clear)

theorem nil_column (h : Γ ⊢[PRAAx] weight A u j ≐ zero) (a : Γ ⊢[PRAAx] integerCells A u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell A i j ≐ qzero := by
  have t := term_le_sum colBody (x := pairT A j) hi
  exact size_nil (integerCells_at a hi hj) (le_congr (col_at _ _ _) h t)

theorem divided_column (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] integerCells A u) (b : Γ ⊢[PRAAx] canonicalCells B u u)
    (e : Γ ⊢[PRAAx] same A (clearMap B q u) u u)
    (hj : Γ ⊢[PRAAx] lt j u) (h : Γ ⊢[PRAAx] weight A u j ≐ zero) :
    Γ ⊢[PRAAx] column B u j := by
  have t := chain (matScale_congr (.eqRefl (ofGaussian oneCode q)) e) (divide_clear hq b)
  unfold column
  ipra_enter [hi] with [h,a,t,hj] using [subst_same,subst_matScale,GaussianRationalHorner.subst_ofGaussian,
    ComplexLogarithmRemainder.subst_oneCode,subst_isIntCell,subst_cell,subst_integerCells,subst_weight]
  have z := nil_column h a hi hj
  exact isIntCell_congr ((read t hi hj).eqSymm.eqTrans ((matScale_at _ _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr (.eqRefl _) z).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right _)))).eqSymm
    isIntCell_qzero

def transform (s e B : PTm n) :=
  let W := halfRank s e
  rightMap B (basis s e) W W W

ipra_subst transform [subst_rightMap,subst_basis,subst_halfRank]

theorem weight_pos (s e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] isometry s e p zero q k X Y) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt zero (weight (transform s e (imag s e p zero q k X q)) (halfRank s e) j) := by
  let W := halfRank s e
  let M := between s e p zero q k X
  have z := extract_clear (Γ := Γ) M W q one
  ipra_rw [Common.mul_one_right q] at z using [subst_same,SpreadCodedTraceFamily.subst_unrealify1,subst_clearMap]
  have g := chain (post (basis s e) W z) (rightMap_scale_left _ _ _ _ _ _)
  have a := integerCells_rightMap (unrealify1_integer (Denominator.base_clear s e p (prime_pos hq) hk h.andE₁))
    (basis_light s e).andE₁
  have m := lt_of_lt_of_le hj hk
  have d := nonintegral s e hp hq hk h hj
  refine .orE (lt_or_le zero _) Prf.hyp0 ?_
  exact .botE _ (d.wk.impE (divided_column (prime_pos hq.wk) a.wk (rightMap_canonical _ _ _ _ _) g.wk m.wk
    (le_antisymm Prf.hyp0 (zero_le _))))

#print axioms nil_column
#print axioms divided_column
#print axioms weight_pos

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
