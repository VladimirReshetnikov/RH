import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTuplePrincipal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseInvariants

/-! # Principal congruence classes in the two enumerations

Tuple displacements lie in the identity fibre of the packed reduction.
Conversely every code in that fibre has a tuple rank reducing to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_pos keyCount coarseData coarseTag deepLifts
  unit changeBase_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m h i X : PTm n}

theorem tupleDisplacement_kernel (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p (signatureDepth a m h)) m one)) :
    let Q := pw p (signatureDepth a m h)
    let g := tupleDisplacement Q p m i
    let X := tupleWord Q m g
    Γ ⊢[PRAAx] lt X (keyCount p a m h) ⋏
      inst2 (coarseTag deepLifts) X (coarseData p a m h) ≐ unit p m := by
  intro Q g X
  have ha := signatureDepth_pos (Γ := Γ) a m h
  have hQ := le_trans hp.andE₁ (le_base_pw ha)
  have hg := tupleDisplacement_lt hp.andE₁ hm ha hi
  have hx : Γ ⊢[PRAAx] lt X (keyCount p a m h) := tupleWord_lt_modular hQ hm g
  have read := (tupleBase_read hp.andE₁ hQ hm (Common.dvd_pw p ha) hg).andE₂
  ipra_rw [tupleDisplacement_zero hp.andE₁ hm ha hi] at read using [subst_tupleWord]
  exact .andI hx ((PackedRectangle.coarseTag.reduce hp hx).eqTrans
    (read.eqSymm.eqTrans (tupleWord_zero_modular hp.andE₁ hm)))

theorem tupleBase_of_kernel (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (hit : Γ ⊢[PRAAx] inst2 (coarseTag deepLifts) X (coarseData p a m h) ≐ unit p m) :
    let Q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] tupleBase Q p m (frameTuple Q m X) ≐ zero := by
  intro Q
  have hQ := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))
  have read := basisRead_modular hQ hm (PackedRectangle.coarseTag.kernelUnit hp hx hit)
  have red := (PackedRectangle.coarseTag.reduce hp hx).eqSymm.eqTrans hit
  have e := (changeBase_eq Q p m m read.andE₂).eqTrans red
  exact (frameTuple_eq p m e).eqTrans
    (tupleReads.index_modular hp.andE₁ hm (.andI (Tuple.total_pos m one hp.andE₁)
      (tupleWord_zero_modular hp.andE₁ hm)))

#print axioms tupleDisplacement_kernel
#print axioms tupleBase_of_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
