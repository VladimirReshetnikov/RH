import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleCopy
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalClasses
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueTests

/-! # Copied coarse functions are fixed on the principal fibre

An element of this fibre translates on the fine space, but
its permutation on the coarse quotient is the identity.
Postcomposition with the sampler gives square fixed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Primes (prime)
open PackedRectangle (signatureDepth signatureDepth_pos subst_signatureDepth kernelFixed
  keyCount subst_keyCount coarseData subst_coarseData coarseTag deepLifts unit subst_unit)
open RationalMatrixAlgebra
open RationalMatrixFamilies (selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a h X : PTm n}

theorem tupleCopy_fixed (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (hit : Γ ⊢[PRAAx] inst2 (coarseTag deepLifts) X (coarseData p a m h) ≐ unit p m) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    let E := tupleCopy Q p m
    Γ ⊢[PRAAx] matEq (matMul (inst2 residueProgram X (pairT Q m)) E N N d) E N d := by
  have ha := signatureDepth_pos (Γ := Γ) a m h
  have hQ := le_trans hp.andE₁ (le_base_pw ha)
  have read := basisRead_modular hQ hm (coarseTag.kernelUnit hp hx hit)
  have e := tupleCopy_action hp.andE₁ hQ hm (Common.dvd_pw p ha) read.andE₁
  dsimp only at e ⊢
  ipra_rw [tupleBase_of_kernel hp hm hx hit] at e using [subst_matEq,subst_matMul,subst_tupleOperator]
  ipra_rw [residueProgram_at,tupleReads.acts_modular hQ hm read] using [subst_matEq,subst_matMul]
  exact matEq_trans e (matEq_trans (matMul_congr_right _ _ _ _ (tupleOperator_zero hp.andE₁ hm))
    (matMul_id_right _ _ _))

theorem tupleCopy_fixed_square (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] kernelFixed residueProgram p m a h N (pairT Q m)
      (matMul (tupleCopy Q p m) (tupleSample Q p m) N (Tuple.total p m one) N) := by
  dsimp only [kernelFixed,selectedFixed]
  ipra_enter [hx,hit] with [hp,hm] using [Fermat.subst_prime,subst_inst2,subst_matEq,subst_matMul,
    subst_keyCount,subst_unit,subst_coarseData,subst_signatureDepth,subst_ap2,subst_pairT,
    Tuple.subst_total,subst_tupleCopy,subst_tupleSample]
  exact matMul_replace_left _ _ (tupleCopy_fixed hp hm hx hit)

#print axioms tupleCopy_fixed
#print axioms tupleCopy_fixed_square

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
