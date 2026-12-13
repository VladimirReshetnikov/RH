import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryDouble

/-! At rank zero the residual matrix alone, reduced modulo three,
determines the forward map and its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {p k q l t : PTm n}

def residualAt (s e p q i : PTm n) :=
  grid two (halfRank s e) (keptUnit s e (zeroLabel s e p q i))

ipra_subst residualAt [subst_grid,subst_halfRank,subst_keptUnit,subst_zeroLabel]

def zeroF : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residualAt (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

theorem zeroF_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 zeroF i (matchData s e p q) ≐ residualAt s e p q i := by
  ipra_eval [zeroF,matchData,subst_residualAt]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem residual_read (hi : Γ ⊢[PRAAx] lt i (isoCount s e p zero q zero)) :
    Γ ⊢[PRAAx] same (forward s e p zero q zero i) (inZero s e p q (residualAt s e p q i))
      (width s e) (width s e) :=
  flip (zero_decode s e hp hq hi).andE₂

theorem residual_unique (hi : Γ ⊢[PRAAx] lt i (isoCount s e p zero q zero))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p zero q zero))
    (h : Γ ⊢[PRAAx] word (halfRank s e) (residualAt s e p q i) ≐
      word (halfRank s e) (residualAt s e p q j)) : Γ ⊢[PRAAx] i ≐ j := by
  have d := divisible (grid_integer _ _ _) (grid_integer _ _ _) h
  have t := inZero_diff s e p q d
  exact diff_unique s e hp (zero_le _) hq (zero_le _) hi hj
    (inZero_integer s e p q (diff_integer _ _ _))
    (copy_diff (residual_read s e hp hq hi) (residual_read s e hp hq hj) t)

theorem zero_distinct :
    Γ ⊢[PRAAx] separates zeroF (matchData s e p q)
      (isoCount s e p zero q zero) (halfRank s e) := by
  unfold separates uniqueAt
  ipra_enter [hi,hj,w] with [hp,hq] using [subst_prime,subst_halfRank,subst_isoCount,
    subst_matchData,subst_word,subst_inst2]
  exact residual_unique _ _ hp hq hj hi
    (word_copy _ (zeroF_at _ _ _ _ _) (zeroF_at _ _ _ _ _) w)

theorem zero_bound : Γ ⊢[PRAAx] le (isoCount s e p zero q zero) (size (halfRank s e)) :=
  card (zero_distinct s e hp hq)

#print axioms zeroF_at
#print axioms residual_read
#print axioms residual_unique
#print axioms zero_distinct
#print axioms zero_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
