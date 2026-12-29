import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalCopy
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalRetraction

/-! # The normalized principal sum projects onto the coarse copy

The sampler returns the original function on the copied columns.
On arbitrary columns, first apply the normalized principal sum,
then sample. The resulting reader retracts the copy and gives
exactly the principal sum in the other order. -/

set_option autoImplicit false
set_option maxHeartbeats 1770000
set_option maxRecDepth 28600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Primes (prime)
open PackedRectangle (signatureDepth signatureDepth_pos subst_signatureDepth identityOperator
  subst_identityOperator kernelWeight subst_kernelWeight kernelRetraction)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m : PTm n}

def principalAverage (p m a h : PTm n) :=
  let Q := pw p (signatureDepth a m h)
  identityOperator residueProgram p m a h (kernelWeight p m a h) (Tuple.total Q m one) (pairT Q m)

ipra_subst principalAverage [subst_identityOperator,subst_kernelWeight,Tuple.subst_total,
  subst_pairT,subst_signatureDepth,subst_ap2]

theorem principalAverage.copy (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    let E := tupleCopy Q p m
    Γ ⊢[PRAAx] matEq (matMul (principalAverage p m a h) E N N d) E N d := by
  intro Q N d E
  let C := tupleSample Q p m
  let J := principalAverage p m a h
  have ha := signatureDepth_pos (Γ := Γ) a m h
  have act := residueProgram_multiplicative (le_trans hp.andE₁ (le_base_pw ha)) hm
  have proj := (identityOperator.projection (matMul E C N d N) hp act).andE₂.andE₁.impE
    (tupleCopy_fixed_square a h hp hm)
  have ret := matMul_inverse_pair_right E N (tupleCopy_left hp.andE₁ hm ha)
  exact ipra_chain matEq_trans [matEq_symm (matMul_congr_right J N N d ret),
    matMul_replace_left E d proj,ret]

theorem principalAverage.split (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    let J := principalAverage p m a h
    let E := tupleCopy Q p m
    let R := matMul (tupleSample Q p m) J d N N
    Γ ⊢[PRAAx] matEq J (matMul E R N d N) N N ⋏ matEq (matMul R E d N d) (identityMat d) d d := by
  have ha := signatureDepth_pos (Γ := Γ) a m h
  have act := residueProgram_multiplicative (le_trans hp.andE₁ (le_base_pw ha)) hm
  exact .andI (kernelRetraction.factor _ hp act (principal_retraction a h hp hm))
    (matEq_trans (matMul_replace_right _ _ (principalAverage.copy a h hp hm))
      (tupleCopy_left hp.andE₁ hm ha))

#print axioms principalAverage.copy
#print axioms principalAverage.split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
