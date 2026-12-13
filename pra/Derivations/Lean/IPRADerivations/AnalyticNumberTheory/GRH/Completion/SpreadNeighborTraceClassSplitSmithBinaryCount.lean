import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryCandidate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorCount

/-! A binary norm obstruction independent of the tower gives two distinct Smith classes. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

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
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open Denominator (two_classes_of_nonrelation)

def absentRow (q x : PTm n) := Fm.all (neg (candidate (Syn.shift q) (Syn.shift x) (var 0)))
def absent (q : PTm n) := Fm.all (absentRow (Syn.shift q) (var 0))
ipra_subst absentRow [Syn.shift_subst,Syn.subst_shift,subst_candidate]
ipra_subst absent [Syn.shift_subst,Syn.subst_shift,subst_absentRow]

theorem absent_at (h : Γ ⊢[PRAAx] absent q) (x y : PTm n) :
    Γ ⊢[PRAAx] neg (candidate q x y) := by
  ipra_specialize h at x as g using [absent,subst_absentRow]
  ipra_elim g at y using [absentRow,subst_candidate]

theorem separate (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] absent q) : Γ ⊢[PRAAx] neg (related s e p zero q one) := by
  refine .impI ?_
  have g := iso_sound s e hp.wk (zero_le _) hq.wk (half_pos _ _) (i := zero)
    (Prf.hyp0 (φ := related s e p zero q one))
  exact (absent_at h.wk _ _).impE (necessary s e (prime_pos hp.wk) hq.wk g)

theorem count (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] absent p) :
    Γ ⊢[PRAAx] le two (classCount s e p) :=
  two_classes_of_nonrelation s e hp (zero_le _) (half_pos s e) (separate s e hp hp h)

theorem mass_gain (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ne : Γ ⊢[PRAAx] neg (p ≐ num 3)) (h : Γ ⊢[PRAAx] absent p) :
    Γ ⊢[PRAAx] le ((two + pred (Ternary.size (halfRank s e))) * common s e p)
      (mass s e p * Ternary.pairSize s e) :=
  le_trans (mul_le_mul_right _ (add_le_add_right _ (count s e hp h))) (Ternary.cm_mass s e hp ne)

#print axioms absent_at
#print axioms separate
#print axioms count
#print axioms mass_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
