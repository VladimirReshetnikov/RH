import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorSide

/-! Undo the rational diagonal on every column except the first
k. This preserves integrality on the entire second packet. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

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




open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)

def outward (p k N : PTm n) :=
  diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N

def readyAt (T C N k i j : PTm n) :=
  le k j ⟶ isIntCell (cell (rightMap T C N N N) i j)

def readyRow (T C N k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    readyAt (Syn.shift T) (Syn.shift C) (Syn.shift N) (Syn.shift k) (Syn.shift i) (var 0))

def ready (T C N k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    readyRow (Syn.shift T) (Syn.shift C) (Syn.shift N) (Syn.shift k) (var 0))

ipra_subst readyAt [subst_cell,subst_isIntCell,subst_rightMap]
ipra_subst readyRow [Syn.subst_shift,Syn.shift_subst,subst_readyAt]
ipra_subst ready [Syn.subst_shift,Syn.shift_subst,subst_readyRow]

theorem ready_at (h : Γ ⊢[PRAAx] ready A B N k) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (d : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] isIntCell (cell (rightMap A B N N N) i j) := by
  have r : Γ ⊢[PRAAx] readyRow A B N k i := by
    ipra_elim h at i with [hi] using [ready,subst_readyRow]
  have v : Γ ⊢[PRAAx] readyAt A B N k i j := by
    ipra_elim r at j with [hj] using [readyRow,subst_readyAt]
  exact v.impE d

theorem undo_reciprocal (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] canonical X)
    (d : Γ ⊢[PRAAx] isIntCell (qmul X (ofGaussian oneCode p))) :
    Γ ⊢[PRAAx] isIntCell X := by
  have t := (qmul_commutative (Γ := Γ) (ofGaussian oneCode p) (naturalPoint p)).eqTrans
    (qmul_naturalPoint_ofGaussian_oneCode hp)
  exact isIntCell_congr ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) t).eqTrans
    (qmul_one_right _ h))) (isIntCell_qmul d (isIntCell_natural p))

theorem undo_one (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] canonical X)
    (u : Γ ⊢[PRAAx] le k j)
    (d : Γ ⊢[PRAAx] isIntCell (qmul X (splitDiagVal (naturalPoint p) (ofGaussian oneCode p) qone k j))) :
    Γ ⊢[PRAAx] isIntCell X := by
  ipra_cases (lt_or_le j (k+k)) as [a,b] with [hp,h,u,d]
  · exact undo_reciprocal hp h (isIntCell_congr (qmul_congr (.eqRefl _) (splitDiagVal_mid _ _ _ _ _ u a)) d)
  · exact isIntCell_congr ((qmul_congr (.eqRefl _) (splitDiagVal_tail _ _ _ _ _ b)).eqTrans
      (qmul_one_right _ h)) d

theorem ready_of_scaled (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] integerCells (rightMap (rightMap A B N N N) (outward p k N) N N N) N) :
    Γ ⊢[PRAAx] ready A B N k := by
  unfold ready readyRow readyAt
  ipra_enter [hi,hj,d] with [hp,h] using [subst_isIntCell,subst_cell,subst_rightMap,subst_integerCells,
    outward,subst_diagSplit,GaussianRationalHorner.subst_ofGaussian,subst_naturalPoint,
    GaussianRationalSyntheticDivision.subst_qone,ComplexLogarithmRemainder.subst_oneCode]
  exact undo_one hp (canonical_at (rightMap_canonical _ _ _ _ _) hi hj) d
    (isIntCell_congr (rightMap_diagSplit_right_at _ _ _ _ _ _ _ _ hi hj) (integerCells_at h hi hj))

#print axioms ready_at
#print axioms undo_reciprocal
#print axioms undo_one
#print axioms ready_of_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
