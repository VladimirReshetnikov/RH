import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalClasses
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreCommutant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseSplitting

/-! # Reading the principal fixed space at lifted representatives

Every displacement to a representative belongs to the packed
identity fibre. Its action fixes each invariant column. Recovery
therefore needs only a single sample from each class. -/

set_option autoImplicit false
set_option maxHeartbeats 1920000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Primes (prime)
open PackedRectangle (signatureDepth signatureDepth_pos subst_signatureDepth kernelFixed
  subst_kernelFixed kernelRetraction)
open RationalMatrixAlgebra
open RationalMatrixFamilies (selectedFixed)
open RationalProjectedEnergy (fixesColumns)
open RationalProjectedEnergy.Regular (pointAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a h W : PTm n}

theorem principal_fixes_fibres (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (fixed : let Q := pw p (signatureDepth a m h)
      Γ ⊢[PRAAx] kernelFixed residueProgram p m a h (Tuple.total Q m one) (pairT Q m) W) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] fixesColumns (pointAction (fibrePermutation true)) N (pairT N (fibreData Q p m)) W N N := by
  dsimp only [fixesColumns] at fixed ⊢
  ipra_enter [hi] with [hp,hm,fixed] using [Fermat.subst_prime,subst_kernelFixed,Tuple.subst_total,
    subst_signatureDepth,subst_ap2,subst_matEq,subst_matMul,subst_inst2,subst_pairT,subst_fibreData]
  ipra_scope i sh Δ shifting [a,m,h]
  have ha := signatureDepth_pos (Γ := Δ) a' m' h'
  have hg := tupleDisplacement_lt hp.andE₁ hm ha hi
  have tag := tupleDisplacement_kernel hp hm hi
  have e := selectedFixed.atIndex fixed tag.andE₁ tag.andE₂
  have act := tupleReads.acts_modular (le_trans hp.andE₁ (le_base_pw ha)) hm (.andI hg (.eqRefl _))
  ipra_rw [residueProgram_at,act] at e using [subst_matEq,subst_matMul]
  ipra_rw [fibre_operator] using [subst_matEq,subst_matMul]
  exact e

theorem principal_retraction (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    let Q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] kernelRetraction residueProgram p m a h (Tuple.total Q m one) (pairT Q m)
      (Tuple.total p m one) (tupleCopy Q p m) (tupleSample Q p m) := by
  dsimp only [kernelRetraction]
  ipra_enter [fixed] with [hp,hm] using [Fermat.subst_prime,subst_kernelFixed,Tuple.subst_total,
    subst_signatureDepth,subst_ap2,subst_matEq,subst_matMul,subst_pairT,subst_tupleCopy,subst_tupleSample]
  exact tupleCopy_recover hp.andE₁ hm (signatureDepth_pos _ _ _) (principal_fixes_fibres hp hm fixed)

#print axioms principal_fixes_fibres
#print axioms principal_retraction

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
