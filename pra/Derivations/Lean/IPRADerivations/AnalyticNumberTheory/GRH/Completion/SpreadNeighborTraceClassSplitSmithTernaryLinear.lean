import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryDouble

/-! Congruence modulo three is linear under scalar multiplication
and addition. These equalities hold over the rationals before checking
integrality of the quotient. -/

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

variable {E : PTm n}

theorem scale_diff (c : PTm n) (h : Γ ⊢[PRAAx] diff N D A B) :
    Γ ⊢[PRAAx] diff N (matScale c D N N) (matScale c A N N) (matScale c B N N) :=
  chain (flip (matScale_sub _ _ _ _ _)) (chain (matScale_congr (.eqRefl _) h)
    (chain (matScale_mul _ _ _ _ _) (chain (matScale_congr
      (GaussianRationalPowerAlgebra.qmul_commutative _ _) (same_refl _ _ _))
      (flip (matScale_mul _ _ _ _ _)))))

theorem interchange (A B X Y N : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matAdd A X N N) (matAdd B Y N N) N N)
      (matAdd (matSub A B N N) (matSub X Y N N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matAdd,subst_matSub]
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans ((qsub_congr (matAdd_at _ _ _ _ _ _ hi hj)
    (matAdd_at _ _ _ _ _ _ hi hj)).eqTrans ?_)
  refine Prf.eqTrans ?_ ((qadd_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm
    (matSub_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)
  ipra_gauss_eq

theorem add_diff (h : Γ ⊢[PRAAx] diff N D A B) (g : Γ ⊢[PRAAx] diff N E X Y) :
    Γ ⊢[PRAAx] diff N (matAdd D E N N) (matAdd A X N N) (matAdd B Y N N) :=
  chain (interchange _ _ _ _ _) (chain (matAdd_congr h g) (flip (matScale_add _ _ _ _ _)))

open SpreadCodedTraceFamily (matScale_kron_right matSub_kron_right kron_same_of_same codedRealify)
open SpreadCodedKroneckerDeterminant (kron)

theorem tensor_diff (C : PTm n) (h : Γ ⊢[PRAAx] diff N D A B) :
    Γ ⊢[PRAAx] diff (two*N) (kron C D two two N N) (kron C A two two N N) (kron C B two two N N) :=
  chain (matSub_kron_right _ _ _ _ _)
    (chain (kron_same_of_same (same_refl _ _ _) h) (flip (matScale_kron_right _ _ _ _ _)))

theorem cm_diff (h : Γ ⊢[PRAAx] diff N D A B) (g : Γ ⊢[PRAAx] diff N E X Y) :
    Γ ⊢[PRAAx] diff (two*N) (codedRealify D E N) (codedRealify A X N) (codedRealify B Y N) :=
  add_diff (double_diff h) (tensor_diff _ g)

theorem restored_diff (s e p k q l : PTm n) (h : Γ ⊢[PRAAx] diff (halfRank s e) D A B)
    (g : Γ ⊢[PRAAx] diff (halfRank s e) E X Y) :
    Γ ⊢[PRAAx] diff (width s e) (restorePair s e p k q l D E)
      (restorePair s e p k q l A X) (restorePair s e p k q l B Y) :=
  transport_diff _ _ (scale_diff _ (cm_diff h g))

#print axioms scale_diff
#print axioms interchange
#print axioms add_diff
#print axioms tensor_diff
#print axioms cm_diff
#print axioms restored_diff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
