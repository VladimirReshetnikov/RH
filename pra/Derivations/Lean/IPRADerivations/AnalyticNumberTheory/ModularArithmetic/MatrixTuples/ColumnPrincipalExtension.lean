import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalAverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseCentral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionTrace

/-! # Extending a coarse operator through the principal average

First average over the principal subgroup, then read the coarse
coordinates. Applying the given operator and copying back gives
an equivariant extension whose coarse reading is the original operator. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Primes (prime)
open PackedRectangle (signatureDepth signatureDepth_pos subst_signatureDepth
  identityOperator kernelWeight)
open RationalCyclicAction (commutes commute_congr)
open RationalInvariantSubspace (extension subst_extension extension_commutes)
open RationalMatrixAlgebra
open RationalProjectedEnergy (preserves preserves_at subst_preserves)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i V : PTm n}

def principalExtension (p m a h V : PTm n) :=
  let Q := pw p (signatureDepth a m h)
  let N := Tuple.total Q m one
  let D := Tuple.total p m one
  let R := matMul (tupleSample Q p m) (principalAverage p m a h) D N N
  extension (tupleCopy Q p m) R V N D

ipra_subst principalExtension [subst_extension,subst_matMul,subst_tupleSample,subst_tupleCopy,
  subst_principalAverage,Tuple.subst_total,subst_signatureDepth,subst_ap2]

theorem principalAverage.commutes (a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p (signatureDepth a m h)) m one)) :
    let Q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] commutes (principalAverage p m a h) (tupleOperator Q m i) (Tuple.total Q m one) := by
  intro Q
  have hQ := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))
  have read : Γ ⊢[PRAAx] tupleReads Q m i (tupleWord Q m i) := .andI hi (.eqRefl _)
  have e := (residueProgram_at Q m (tupleWord Q m i) (Γ := Γ)).eqTrans
    (tupleReads.acts_modular hQ hm read)
  exact commute_congr (matEq_of_eq e.eqSymm)
    (matEq_symm (identityOperator.commutes (a := a) (h := h) (kernelWeight p m a h) hp
      (residueProgram_multiplicative hQ hm) (tupleWord_basis hQ hm hi)))

theorem principalExtension.commutes (a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (op : let D := Tuple.total p m one
      Γ ⊢[PRAAx] preserves tupleAction V D D (pairT D (Tuple.args p m one)))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p (signatureDepth a m h)) m one)) :
    let Q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] commutes (principalExtension p m a h V) (tupleOperator Q m i) (Tuple.total Q m one) := by
  intro Q
  let N := Tuple.total Q m one
  let D := Tuple.total p m one
  let R := matMul (tupleSample Q p m) (principalAverage p m a h) D N N
  have ha := signatureDepth_pos (Γ := Γ) a m h
  have hQ := le_trans hp.andE₁ (le_base_pw ha)
  have split := principalAverage.split a h hp hm
  have link := tupleCopy_action hp.andE₁ hQ hm (Common.dvd_pw p ha) hi
  have low := matEq_trans (matMul_congr_right R D N D link)
    (matMul_inverse_pair_left _ D split.andE₂)
  have bound := (tupleBase_read hp.andE₁ hQ hm (Common.dvd_pw p ha) hi).andE₁
  exact extension_commutes (matEq_symm split.andE₁) (principalAverage.copy a h hp hm)
    split.andE₂ (principalAverage.commutes a h hp hm hi) (commute_congr low (preserves_at op bound))

theorem principalExtension.preserves (a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (op : let D := Tuple.total p m one
      Γ ⊢[PRAAx] preserves tupleAction V D D (pairT D (Tuple.args p m one))) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] preserves tupleAction (principalExtension p m a h V) N N (pairT N (Tuple.args Q m one)) := by
  dsimp only [RationalProjectedEnergy.preserves]
  ipra_enter [hi] with [hp,hm,op] using [Fermat.subst_prime,subst_preserves,subst_principalExtension,
    Tuple.subst_total,Tuple.subst_args,subst_signatureDepth,subst_ap2,subst_pairT,
    subst_matEq,subst_matMul,subst_inst2]
  exact principalExtension.commutes _ _ hp hm op hi

theorem principalExtension.read (a h V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) :
    let Q := pw p (signatureDepth a m h)
    let D := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (coarseRead Q p m (principalExtension p m a h V)) V D D := by
  intro Q D
  let N := Tuple.total Q m one
  let E := tupleCopy Q p m
  let C := tupleSample Q p m
  have ret := (principalAverage.split a h hp hm).andE₂
  have back := matMul_inverse_pair_right (matMul E V N D D) N ret
  exact matEq_trans (matMul_congr_right C D N D back)
    (matMul_inverse_pair_left V D (tupleCopy_left hp.andE₁ hm (signatureDepth_pos a m h)))

#print axioms principalAverage.commutes
#print axioms principalExtension.commutes
#print axioms principalExtension.preserves
#print axioms principalExtension.read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
