import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryPack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryStep

/-! A pair of congruent matrices with integral inverses defines a
transition by multiplication congruent to the identity. -/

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


def diff (N D A B : PTm n) := same (matSub A B N N) (matScale triple D N N) N N

ipra_subst diff [subst_same,subst_matSub,subst_matScale,subst_signed]

theorem right_diff (X : PTm n) (h : Γ ⊢[PRAAx] diff N D A B) :
    Γ ⊢[PRAAx] diff N (rightMap D X N N N) (rightMap A X N N N) (rightMap B X N N N) :=
  chain (flip (rightMap_sub_left _ _ _ _ _ _)) (chain (post X N h) (rightMap_scale_left _ _ _ _ _ _))

theorem left_diff (X : PTm n) (h : Γ ⊢[PRAAx] diff N D A B) :
    Γ ⊢[PRAAx] diff N (rightMap X D N N N) (rightMap X A N N N) (rightMap X B N N N) :=
  chain (flip (rightMap_sub_right _ _ _ _ _ _)) (chain (pre X N h) (rightMap_scale_right _ _ _ _ _ _))

theorem copy_diff (u : Γ ⊢[PRAAx] same U A N N) (v : Γ ⊢[PRAAx] same V B N N)
    (h : Γ ⊢[PRAAx] diff N D A B) : Γ ⊢[PRAAx] diff N D U V :=
  chain (matSub_congr u v) h

theorem invert_diff (h : Γ ⊢[PRAAx] diff N D A B) (b : Γ ⊢[PRAAx] inversePair B V N) :
    Γ ⊢[PRAAx] diff N (rightMap D V N N N) (rightMap A V N N N) (matId N) :=
  copy_diff (same_refl _ _ _) (flip b.andE₁) (right_diff V h)

theorem incline_of_diff (h : Γ ⊢[PRAAx] diff N D A (matId N)) (x : Γ ⊢[PRAAx] integerCells X N)
    (y : Γ ⊢[PRAAx] same Y (rightMap A X N N N) N N) : Γ ⊢[PRAAx] incline D N Y X :=
  copy_diff y (flip (rightMap_id_left _ _ _ (integer_canonical x))) (right_diff X h)

theorem cancel_diff (a : Γ ⊢[PRAAx] integerCells A N) (b : Γ ⊢[PRAAx] inversePair B V N)
    (h : Γ ⊢[PRAAx] same (rightMap (rightMap A V N N N) B N N N) B N N) :
    Γ ⊢[PRAAx] same A B N N :=
  chain (flip (rightMap_id_right _ _ _ (integer_canonical a)))
    (chain (pre A N (flip b.andE₂)) (chain (flip (assoc _ _ _ _ _ _ _)) h))

#print axioms right_diff
#print axioms left_diff
#print axioms copy_diff
#print axioms invert_diff
#print axioms incline_of_diff
#print axioms cancel_diff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
