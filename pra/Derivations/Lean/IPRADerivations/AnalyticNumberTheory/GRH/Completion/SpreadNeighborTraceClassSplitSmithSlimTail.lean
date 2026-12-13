import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimScalar

/-! When the initial entries of a test column vanish, the integral
tail of the chart suffices to pair against it. -/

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
open GaussianRationalSyntheticDivision (qmul_zero_right)
open Denominator (ready ready_at subst_ready)

theorem int_sum (f : PTm 2) (m x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ isIntCell (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] isIntCell (sum f m x) := by
  ipra_binduct_upto m using [subst_isIntCell,subst_sum]
  · exact isIntCell_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm isIntCell_qzero
  · ipra_step [ih,hi] using [subst_isIntCell,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ] using [subst_isIntCell]
    exact isIntCell_qadd ih (h.allOpen.wk.wk.impE hi)

def tail (D k j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ cell (Syn.shift D) (var 0) (Syn.shift j) ≐ qzero)
ipra_subst tail [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_qzero]

theorem pair_at (a : Γ ⊢[PRAAx] ready X J N k)
    (b : Γ ⊢[PRAAx] integerCells D N) (g : Γ ⊢[PRAAx] tail D k j)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] isIntCell (qmul (cell (rightMap X J N N N) i t) (cell D t j)) := by
  ipra_cases (lt_or_le t k) as [h,d] with [a,b,g,hi,hj,ht]
  · have v : lt t k :: Γ ⊢[PRAAx] cell D t j ≐ qzero := by
      ipra_elim g at t with [h] using [tail,subst_cell,subst_qzero]
    exact isIntCell_congr ((qmul_congr (.eqRefl _) v).eqTrans (qmul_zero_right _)).eqSymm isIntCell_qzero
  · exact isIntCell_qmul (ready_at a hi ht d) (integerCells_at b ht hj)

theorem tail_pair (a : Γ ⊢[PRAAx] ready X J N k)
    (b : Γ ⊢[PRAAx] integerCells D N) (g : Γ ⊢[PRAAx] tail D k j)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] isIntCell (cell (rightMap (rightMap X J N N N) D N N N) i j) := by
  refine isIntCell_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  apply int_sum
  ipra_enter [ht] with [a,b,g,hi,hj] using [subst_ready,subst_integerCells,subst_tail,
    subst_isIntCell,subst_inst2,subst_scalarData,subst_rightMap]
  exact isIntCell_congr (scalar_body_at _ _ _ _ _).eqSymm (pair_at a b g hi hj ht)

#print axioms int_sum
#print axioms pair_at
#print axioms tail_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
