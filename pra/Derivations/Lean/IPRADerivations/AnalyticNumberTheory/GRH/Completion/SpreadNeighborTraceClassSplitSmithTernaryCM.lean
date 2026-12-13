import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryInteger

/-! On a chart with denominator one modulo three, both reduced
CM blocks together separate the isometry list. -/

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
open SpreadCodedTraceFamily (unrealify0 unrealify1 subst_unrealify0 subst_unrealify1 integerCells_codedRealify)

def realPart (s e p k q l i : PTm n) :=
  unrealify0 (cleared s e p k q l (forward s e p k q l i)) (halfRank s e)
def imagPart (s e p k q l i : PTm n) :=
  unrealify1 (cleared s e p k q l (forward s e p k q l i)) (halfRank s e)

ipra_subst realPart [subst_unrealify0,subst_cleared,subst_forward,subst_halfRank]
ipra_subst imagPart [subst_unrealify1,subst_cleared,subst_forward,subst_halfRank]

variable {E : PTm n}
variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem cm_integral (r : Γ ⊢[PRAAx] p*(p*q*q) ≐ t*num 3+one)
    (d : Γ ⊢[PRAAx] integerCells D (halfRank s e)) (f : Γ ⊢[PRAAx] integerCells E (halfRank s e))
    (a : Γ ⊢[PRAAx] integerCells A (width s e)) (b : Γ ⊢[PRAAx] integerCells B (width s e))
    (h : Γ ⊢[PRAAx] diff (width s e) (restorePair s e p k q l D E) A B) :
    Γ ⊢[PRAAx] integerCells (restorePair s e p k q l D E) (width s e) := by
  have u := le_trans (le_succ_self one) hp.andE₁
  have v := le_trans (le_succ_self one) hq.andE₁
  have c := recover_denominator s e u hk v hl (integerCells_codedRealify d f)
  exact integral_third r (rightMap_canonical _ _ _ _ _) c a b h

theorem cm_unique (r : Γ ⊢[PRAAx] p*(p*q*q) ≐ t*num 3+one)
    (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (u : Γ ⊢[PRAAx] word (halfRank s e) (realPart s e p k q l i) ≐
      word (halfRank s e) (realPart s e p k q l j))
    (v : Γ ⊢[PRAAx] word (halfRank s e) (imagPart s e p k q l i) ≐
      word (halfRank s e) (imagPart s e p k q l j)) : Γ ⊢[PRAAx] i ≐ j := by
  have a := (iso_sound s e hp hk hq hl hi).andE₁
  have b := (iso_sound s e hp hk hq hl hj).andE₁
  have x := admissible_of_maps s e hp hk hq hl a
  have y := admissible_of_maps s e hp hk hq hl b
  have d := divisible x.andE₁.andE₁ y.andE₁.andE₁ u
  have f := divisible x.andE₁.andE₂.andE₁ y.andE₁.andE₂.andE₁ v
  have w := copy_diff (flip x.andE₂) (flip y.andE₂) (restored_diff s e p k q l d f)
  exact diff_unique s e hp hk hq hl hi hj
    (cm_integral s e hp hk hq hl r (diff_integer _ _ _) (diff_integer _ _ _) a.andE₁ b.andE₁ w) w

#print axioms cm_integral
#print axioms cm_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
