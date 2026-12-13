import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimScalar

/-! A scalar row bounded in absolute value pairs with an integral
column at a cost proportional to the sum of its absolute entries. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)

theorem sum_size (f g : PTm 2) (m x y r : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      isIntCell (inst2 f (var 0) (Syn.shift x)) ⋏
      le (size (inst2 f (var 0) (Syn.shift x))) (Syn.shift r * inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] isIntCell (sum f m x) ⋏ le (size (sum f m x)) (r * ap2 (sumF g) m y) := by
  ipra_binduct_upto m using [subst_isIntCell,subst_size,subst_sum,subst_ap2]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero, size_zero] using [subst_isIntCell,subst_size]
    exact .andI isIntCell_qzero (zero_le _)
  · ipra_step [ih,hi] using [subst_isIntCell,subst_size,subst_sum,subst_ap2]
    have e := h.allOpen.wk.wk.impE hi
    ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ'] using [subst_isIntCell,subst_size]
    refine .andI (isIntCell_qadd ih.andE₁ e.andE₁) ?_
    exact le_trans (size_add ih.andE₁ e.andE₁)
      (le_congr (.eqRefl _) ((mul_add _ _ _).eqSymm) (Common.add_le_add ih.andE₂ e.andE₂))

def colBody : PTm 2 := size (cell (fstT (var 1)) (var 0) (sndT (var 1)))
def weight (X N j : PTm n) := ap2 (sumF colBody) N (pairT X j)
ipra_subst weight [subst_ap2]

theorem col_at (X i j : PTm n) :
    Γ ⊢[PRAAx] inst2 colBody i (pairT X j) ≐ size (cell X i j) := by
  ipra_eval [colBody,subst_size,subst_cell]

theorem pair_weight (a : Γ ⊢[PRAAx] integerCells A N) (b : Γ ⊢[PRAAx] integerCells B N)
    (d : Γ ⊢[PRAAx] inside r N A) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (magnitude (rightMap A B N N N) i j) (r * weight B N j) := by
  refine le_congr (size_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm) (.eqRefl _) ?_
  refine (sum_size scalarBody colBody N (scalarData A B i j) (pairT B j) r ?_).andE₂
  ipra_enter [ht] with [a,b,d,hi,hj] using [subst_integerCells,subst_inside,subst_size,subst_inst2,
    subst_isIntCell,subst_scalarData]
  ipra_rw [scalar_body_at,col_at] using [subst_isIntCell,subst_size]
  have x := integerCells_at a hi ht
  have y := integerCells_at b ht hj
  exact .andI (isIntCell_qmul x y)
    (le_congr (size_mul x y).eqSymm (.eqRefl _) (mul_le_mul_right _ (inside_at d hi ht)))

#print axioms sum_size
#print axioms col_at
#print axioms pair_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
