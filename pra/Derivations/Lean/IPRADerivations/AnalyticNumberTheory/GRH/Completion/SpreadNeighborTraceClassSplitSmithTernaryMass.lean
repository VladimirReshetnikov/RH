import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryCount

/-! Every retained class has normalized weight at least the
reciprocal ternary capacity. -/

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

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem order_bound (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] le (orderAt s e p i) (size (width s e)) :=
  iso_bound s e hp (class_kept s e hi).andE₁ hp (class_kept s e hi).andE₁

theorem weight_bound (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] le (common s e p) (inst2 weights i (data s e p) * size (width s e)) :=
  le_congr (weight_exact s e hp hi) (.eqRefl _) (mul_le_mul_left _ (order_bound s e hp hi))

theorem class_mass :
    Γ ⊢[PRAAx] le (classCount s e p * common s e p) (mass s e p * size (width s e)) := by
  refine le_congr (congrMul (sum_one_body _ zero) (.eqRefl _)) (.eqRefl _) ?_
  unfold mass
  ipra_sum_lin on (classCount s e p) [hi] with [hp] using [subst_prime,subst_classCount,subst_data,
    subst_common,subst_size,subst_width]
  exact weight_bound _ _ hp hi

#print axioms order_bound
#print axioms weight_bound
#print axioms class_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
