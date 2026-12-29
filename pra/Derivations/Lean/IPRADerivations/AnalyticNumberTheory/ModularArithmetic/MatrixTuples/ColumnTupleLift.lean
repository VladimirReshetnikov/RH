import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleCopy
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseAction

/-! # Lifting a unit acts by the original matrix on copied columns

Changing the base of the packed code need not preserve products.
The lift is invertible and reduces to the required code, so
its action on functions of the reduction is determined. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 26800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Primes (prime)
open PackedRectangle (signatureDepth signatureDepth_pos coarseTag coarseLift basisChange changeBase_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m X Y : PTm n}

theorem tupleCopy_lift (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] basisChange p m X Y) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    let E := tupleCopy Q p m
    Γ ⊢[PRAAx] matEq (matMul (inst2 residueProgram (coarseLift p m a h X) (pairT Q m)) E N N d)
      (matMul E (residueAction p m X) N d d) N d := by
  intro Q N d E
  have ha := signatureDepth_pos (Γ := Γ) a m h
  have hQ := le_trans hp.andE₁ (le_base_pw ha)
  have lift := coarseTag.lift a h hp b
  have read := basisRead_modular hQ hm lift.andE₁
  have reduce := (coarseTag.reduce (a := a) (h := h) (m := m) hp lift.andE₁.andE₁).eqSymm.eqTrans lift.andE₂
  have code := (changeBase_eq Q p m m read.andE₂).eqTrans reduce
  have rank : Γ ⊢[PRAAx] tupleBase Q p m (frameTuple Q m (coarseLift p m a h X)) ≐ frameTuple p m X :=
    frameTuple_eq p m code
  have e := tupleCopy_action hp.andE₁ hQ hm (Common.dvd_pw p ha) read.andE₁
  unfold coarseLift at rank ⊢
  dsimp only at e
  ipra_rw [rank] at e using [subst_matEq,subst_matMul,subst_tupleOperator]
  ipra_rw [residueProgram_at,tupleReads.acts_modular hQ hm read,
    tupleReads.acts_modular hp.andE₁ hm (basisRead_modular hp.andE₁ hm b)] using [subst_matEq,subst_matMul]
  exact e

#print axioms tupleCopy_lift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
