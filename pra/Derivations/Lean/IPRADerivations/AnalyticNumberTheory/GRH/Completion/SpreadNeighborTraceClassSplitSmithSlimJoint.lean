import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimFilter

/-! Combine all target ranks into the same reduced filtered grid.
The label determines the summand, and the word recovers its index. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open Denominator (total targetArgs targetCounts target_spec rankOf subst_targetArgs subst_total)
open LeanProofs.IPRA.Foundations.DisjointSums (Sp owner reconstruct)

def joint (s e p q i : PTm n) :=
  code s e p q (rankOf s e p zero q i) (Denominator.indexOf s e p zero q i)

ipra_subst joint [subst_code,rankOf,Denominator.indexOf,Sp,owner,Search.mu,subst_ap2,subst_sampleSize,subst_targetArgs]

theorem joint_lt (s e p q i : PTm n) :
    Γ ⊢[PRAAx] lt (joint s e p q i) (volume q (halfRank s e)) :=
  small_word_lt s e p q (rankOf s e p zero q i) (forward s e p zero q (rankOf s e p zero q i) (Denominator.indexOf s e p zero q i))

theorem label_congr (s e q : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] label s e q A ≐ label s e q B := by
  ipra_rw [h] using [subst_label]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem joint_hit (h : Γ ⊢[PRAAx] lt i (total s e p zero q)) :
    Γ ⊢[PRAAx] hit s e q (joint s e p q i) ≐ one :=
  pass s e hp hq (target_spec s e h).andE₁ (target_spec s e h).andE₂

theorem distinct (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (a : Γ ⊢[PRAAx] lt i (isoCount s e p zero q k))
    (b : Γ ⊢[PRAAx] lt j (isoCount s e p zero q l))
    (d : Γ ⊢[PRAAx] code s e p q k i ≐ code s e p q l j) :
    Γ ⊢[PRAAx] k ≐ l ⋏ i ≐ j := by
  have r := (code_label s e hp hq hk a).eqSymm.eqTrans
    ((label_congr s e q d).eqTrans (code_label s e hp hq hl b))
  ipra_rw [← r] at b using [subst_isoCount]
  ipra_rw [← r] at d using [subst_code]
  exact .andI r (code_unique s e hp hq hk a b d)

theorem joint_unique (a : Γ ⊢[PRAAx] lt i (total s e p zero q))
    (b : Γ ⊢[PRAAx] lt j (total s e p zero q))
    (d : Γ ⊢[PRAAx] joint s e p q i ≐ joint s e p q j) : Γ ⊢[PRAAx] i ≐ j := by
  have x := target_spec s e a
  have y := target_spec s e b
  have t := distinct s e hp hq x.andE₁ y.andE₁ x.andE₂ y.andE₂ d
  have r (v : PTm n) := reconstruct (Γ := Γ) (B := targetCounts) (N := sampleSize s e)
    (z := v) (x := targetArgs s e p zero q)
  exact (r i).eqTrans ((congrAdd (congrAp2 _ t.andE₁ (.eqRefl _)) t.andE₂).eqTrans (r j).eqSymm)

#print axioms joint_lt
#print axioms label_congr
#print axioms joint_hit
#print axioms distinct
#print axioms joint_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
