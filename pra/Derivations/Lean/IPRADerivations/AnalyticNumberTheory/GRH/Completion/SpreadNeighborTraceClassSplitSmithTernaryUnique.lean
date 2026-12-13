import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryForward

/-! The integral congruence argument applied to the two-trace
isometry list. A single forward ternary label determines the pair. -/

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

theorem copy_same (u : Γ ⊢[PRAAx] X ≐ A) (v : Γ ⊢[PRAAx] Y ≐ B)
    (h : Γ ⊢[PRAAx] same X Y N N) : Γ ⊢[PRAAx] same A B N N := by
  ipra_rw [u,v] at h using [subst_same]
  exact h

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem shift_fixed (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (a : Γ ⊢[PRAAx] integerCells D (width s e))
    (d : Γ ⊢[PRAAx] diff (width s e) D (shiftBy s e p k q l i j) (matId (width s e))) :
    let N := width s e
    let B := forward s e p k q l j
    Γ ⊢[PRAAx] same (rightMap (shiftBy s e p k q l i j) B N N N) B N N := by
  have f := fixed a (move_family s e hp hk hq hl hi hj d) hj
  have g := move_spec s e hp hk hp hk hq hl (shifted_iso s e hp hk hq hl hi hj) hj
  exact chain (flip g.andE₂) (copy_same (nextF_at _ _ _ _ _ _ _ _ _) (listF_at _ _ _ _ _ _ _ _ _) f)

theorem diff_unique (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (a : Γ ⊢[PRAAx] integerCells D (width s e))
    (d : Γ ⊢[PRAAx] diff (width s e) D (forward s e p k q l i) (forward s e p k q l j)) :
    Γ ⊢[PRAAx] i ≐ j := by
  have A := iso_sound s e hp hk hq hl hi
  have B := iso_sound s e hp hk hq hl hj
  have b := B.andE₂.andE₂
  have h := shift_fixed s e hp hk hq hl hi hj (integerCells_rightMap a B.andE₂.andE₁.andE₁)
    (invert_diff d b)
  exact iso_unique s e hp hk hq hl hi hj (cancel_diff A.andE₁.andE₁ b h)

theorem word_unique (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (h : Γ ⊢[PRAAx] word (width s e) (forward s e p k q l i) ≐
      word (width s e) (forward s e p k q l j)) : Γ ⊢[PRAAx] i ≐ j :=
  diff_unique s e hp hk hq hl hi hj (diff_integer _ _ _) (divisible
    (iso_sound s e hp hk hq hl hi).andE₁.andE₁ (iso_sound s e hp hk hq hl hj).andE₁.andE₁ h)

#print axioms shift_fixed
#print axioms diff_unique
#print axioms word_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
