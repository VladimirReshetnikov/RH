import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRecovery

/-! # Recovery of functions constant on the reduction fibres

Read a column at the lifted representatives and copy the values
back to the fine level. The displacement representatives recover
any family of columns fixed by all the fibre translations. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalCoordinateProjection (rows subst_rows classBounded class_orbitRepresentatives)
open RationalMatrixAlgebra
open RationalProjectedEnergy (fixesColumns orbitRepresentatives)
open RationalProjectedEnergy.Regular (pointAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m a W k : PTm n}

def tupleCopy (Q p m : PTm n) :=
  rows lowerRank (Tuple.total Q m one) (Tuple.total p m one) (levelData Q p m)

def tupleSample (Q p m : PTm n) :=
  rows raiseRank (Tuple.total p m one) (Tuple.total Q m one) (levelData Q p m)

ipra_subst tupleCopy [subst_rows,Tuple.subst_total,subst_levelData]
ipra_subst tupleSample [subst_rows,Tuple.subst_total,subst_levelData]

theorem lowerRank_bounded (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] classBounded lowerRank (Tuple.total Q m one) (Tuple.total p m one) (levelData Q p m) := by
  unfold classBounded
  ipra_enter [hi] with [hp,hQ,hm,hd] using [subst_inst2,Tuple.subst_total,subst_levelData,dvd]
  ipra_rw [lowerRank_at]
  exact (tupleBase_read hp hQ hm hd hi).andE₁

theorem tupleCopy_recover (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a)
    (fix : let Q := pw p a
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] fixesColumns (pointAction (fibrePermutation true)) N (pairT N (fibreData Q p m)) W N k) :
    let Q := pw p a
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    Γ ⊢[PRAAx] matEq W (matMul (tupleCopy Q p m) (matMul (tupleSample Q p m) W d N k) N d k) N k := by
  have hQ := le_trans hp (le_base_pw ha)
  have b := lowerRank_bounded hp hQ hm (Common.dvd_pw p ha)
  exact orbitRepresentatives.recover (Tuple.total_pos m one hQ) (fibre_action hp hm ha)
    (class_orbitRepresentatives b (fibre_reaches hp hm ha)) fix

#print axioms lowerRank_bounded
#print axioms tupleCopy_recover

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
