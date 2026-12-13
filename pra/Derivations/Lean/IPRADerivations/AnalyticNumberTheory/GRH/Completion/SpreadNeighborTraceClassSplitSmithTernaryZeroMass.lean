import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryZero

/-! A common, explicit mass contribution from the zero rank.
The exponent uses the residual rank, and the base is three. -/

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

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp

theorem zero_price :
    Γ ⊢[PRAAx] le (common s e p) (rankWeight s e p zero * size (halfRank s e)) :=
  le_congr (rankWeight_exact s e hp (zero_le _)) (.eqRefl _)
    (mul_le_mul_left _ (zero_bound s e hp hp))

theorem mass_three :
    Γ ⊢[PRAAx] le (common s e p) (mass s e p * size (halfRank s e)) :=
  le_trans (zero_price s e hp) (mul_le_mul_right _ (term_le_sum weights
    (x := data s e p) (class_complete s e hp (zero_le _)).andE₁))

include hq

theorem overlap_three :
    Γ ⊢[PRAAx] le (common s e p * common s e q) (overlap s e p q * size (halfRank s e)) := by
  refine le_trans (mul_le_mul_right _ (zero_price s e hp)) ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right _ (zero_contribution s e hp hq))

#print axioms zero_price
#print axioms mass_three
#print axioms overlap_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
