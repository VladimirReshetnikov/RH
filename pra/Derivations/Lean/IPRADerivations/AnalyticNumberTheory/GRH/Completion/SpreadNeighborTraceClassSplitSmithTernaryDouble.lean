import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryDifference

/-! The congruence of residual blocks is preserved on doubling and
passing to a pair of integral charts. -/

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

open SpreadCodedTraceFamily (integerCells_codedRealify integerCells_matZero matScale_kron_right
  matSub_kron_right kron_same_of_same)

theorem double_integer (h : Γ ⊢[PRAAx] integerCells A N) :
    Γ ⊢[PRAAx] integerCells (doubled A N) (two*N) :=
  copy_cells (flip (doubled_real A N)) (integerCells_codedRealify h (integerCells_matZero N))

theorem double_diff (h : Γ ⊢[PRAAx] diff N D A B) :
    Γ ⊢[PRAAx] diff (two*N) (doubled D N) (doubled A N) (doubled B N) :=
  chain (matSub_kron_right (matId two) A B two N)
    (chain (kron_same_of_same (same_refl _ _ _) h) (flip (matScale_kron_right _ _ _ _ _)))

theorem transport_diff (U V : PTm n) (h : Γ ⊢[PRAAx] diff N D A B) :
    Γ ⊢[PRAAx] diff N (transport U D V N) (transport U A V N) (transport U B V N) :=
  left_diff U (right_diff V h)

def inZero (s e p q A : PTm n) :=
  transport (inbound s e p zero) (doubled A (halfRank s e)) (outbound s e q zero) (width s e)

theorem inZero_integer (s e p q : PTm n) (h : Γ ⊢[PRAAx] integerCells A (halfRank s e)) :
    Γ ⊢[PRAAx] integerCells (inZero s e p q A) (width s e) :=
  integerCells_rightMap (zero_bases _ _ _).andE₂
    (integerCells_rightMap (double_integer h) (zero_bases _ _ _).andE₁)

theorem inZero_diff (s e p q : PTm n) (h : Γ ⊢[PRAAx] diff (halfRank s e) D A B) :
    Γ ⊢[PRAAx] diff (width s e) (inZero s e p q D) (inZero s e p q A) (inZero s e p q B) :=
  transport_diff _ _ (double_diff h)

#print axioms double_integer
#print axioms double_diff
#print axioms transport_diff
#print axioms inZero_integer
#print axioms inZero_diff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
