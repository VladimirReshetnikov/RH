import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimFront

/-! Integral column tests for matrix and tensor products. -/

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





open LeanProofs.IPRA.Foundations.FiniteSetExponential (fst_lt snd_lt)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)

def column (X N j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ isIntCell (cell (Syn.shift X) (var 0) (Syn.shift j)))
ipra_subst column [Syn.shift_subst,Syn.subst_shift,subst_isIntCell,subst_cell]

theorem column_at (h : Γ ⊢[PRAAx] column X N j) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] isIntCell (cell X i j) := by
  ipra_elim h at i with [hi] using [column,subst_isIntCell,subst_cell]

theorem column_product (a : Γ ⊢[PRAAx] integerCells A N)
    (b : Γ ⊢[PRAAx] column B N j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column (rightMap A B N N N) N j := by
  unfold column
  ipra_enter [hi] with [a,b,hj] using [subst_integerCells,subst_column,subst_cell,subst_isIntCell,subst_rightMap]
  refine isIntCell_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  apply int_sum
  ipra_enter [ht] with [a,b,hi] using [subst_integerCells,subst_column,subst_isIntCell,subst_inst2,subst_scalarData]
  exact isIntCell_congr (scalar_body_at _ _ _ _ _).eqSymm
    (isIntCell_qmul (integerCells_at a hi ht) (column_at b ht))

theorem column_kron_at (x : Γ ⊢[PRAAx] integerCells X two)
    (a : Γ ⊢[PRAAx] column A u j) (hj : Γ ⊢[PRAAx] lt j u)
    (hb : Γ ⊢[PRAAx] lt b two) (hi : Γ ⊢[PRAAx] lt i (two*u)) :
    Γ ⊢[PRAAx] isIntCell (cell (kron X A two two u u) i (u*b+j)) := by
  have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have g := isKron_read (kron_isKron X A two two u u) (fst_lt e hi) (snd_lt e i) hb hj
  ipra_rw [← (div_mod_at (x := i) e).andE₁] at g using [subst_cell]
  exact isIntCell_congr g.eqSymm
    (isIntCell_qmul (integerCells_at x (fst_lt e hi) hb) (column_at a (snd_lt e i)))

theorem column_copy (f : Γ ⊢[PRAAx] same A B N N)
    (g : Γ ⊢[PRAAx] column B N j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column A N j := by
  unfold column
  ipra_enter [hi] with [f,g,hj] using [subst_same,subst_column,subst_isIntCell,subst_cell]
  exact isIntCell_congr (read f hi hj).eqSymm (column_at g hi)

#print axioms column_at
#print axioms column_product
#print axioms column_kron_at
#print axioms column_copy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
