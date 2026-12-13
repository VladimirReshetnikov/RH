import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryPair

/-! Bound the two-trace isometry count by the square of the ternary
capacity of a residual block. -/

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

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

variable (r : Γ ⊢[PRAAx] p*(p*q*q) ≐ t*num 3+one)
include r

theorem pair_unique (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (h : Γ ⊢[PRAAx] pairLabel s e p k q l i ≐ pairLabel s e p k q l j) : Γ ⊢[PRAAx] i ≐ j := by
  have d := unpack_label (word_lt _ _) (word_lt _ _) h
  exact cm_unique s e hp hk hq hl r hi hj d.andE₁ d.andE₂

theorem pair_cancel (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    Γ ⊢[PRAAx] inst2 pairG (pairLabel s e p k q l i) (pairArgs s e p k q l) ≐ i := by
  have u := (pairTestF_at (Γ := Γ) s e p k q l i (pairLabel s e p k q l i)).eqTrans
    ((congrMonus (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (monus_self _))
  have b := Search.search_found (f := pairTestF) u hi
  have d := Common.eq_of_eqb_compl_zero ((pairTestF_at _ _ _ _ _ _ _ _).eqSymm.eqTrans b.andE₂.andE₁)
  exact (pairG_at _ _ _ _ _ _ _).eqTrans (pair_unique s e hp hk hq hl r b.andE₁ hi d)

theorem pair_count : Γ ⊢[PRAAx] le (isoCount s e p k q l) (pairSize s e) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (SpreadResidueInjection.count_lower pairF pairG one _ _ (pairArgs s e p k q l) zero one ?_)
  ipra_enter [hi] with [hp,hk,hq,hl,r] using [subst_prime,subst_halfRank,subst_pairArgs,
    subst_isoCount,subst_pairSize]
  refine .andI (lt_congr (pairF_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (pair_bound _ _ _ _ _ _ _))
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 pairG (pairF_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (pair_cancel _ _ hp hk hq hl r hi)

#print axioms pair_unique
#print axioms pair_cancel
#print axioms pair_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
