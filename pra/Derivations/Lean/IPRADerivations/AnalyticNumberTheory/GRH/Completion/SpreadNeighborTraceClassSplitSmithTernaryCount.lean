import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryInject

/-! Uniformly in the primes and the two ranks, the number of
isometries is bounded by three to the square of the tower width. -/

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

theorem word_copy (N : PTm n) (u : Γ ⊢[PRAAx] X ≐ A) (v : Γ ⊢[PRAAx] Y ≐ B)
    (h : Γ ⊢[PRAAx] word N X ≐ word N Y) : Γ ⊢[PRAAx] word N A ≐ word N B := by
  ipra_rw [u,v] at h using [subst_word]
  exact h

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem distinct :
    Γ ⊢[PRAAx] separates listF (moveArgs s e p k p k q l zero zero)
      (isoCount s e p k q l) (width s e) := by
  unfold separates uniqueAt
  ipra_enter [hi,hj,w] with [hp,hk,hq,hl] using [subst_prime,subst_halfRank,subst_width,subst_isoCount,
    subst_moveArgs,subst_word,subst_inst2]
  exact word_unique _ _ hp hk hq hl hj hi
    (word_copy _ (listF_at _ _ _ _ _ _ _ _ _) (listF_at _ _ _ _ _ _ _ _ _) w)

theorem iso_bound : Γ ⊢[PRAAx] le (isoCount s e p k q l) (size (width s e)) :=
  card (distinct s e hp hk hq hl)

#print axioms word_copy
#print axioms distinct
#print axioms iso_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
