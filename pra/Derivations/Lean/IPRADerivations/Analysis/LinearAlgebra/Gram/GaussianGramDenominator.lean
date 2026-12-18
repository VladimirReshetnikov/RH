import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalNonzeroLower

/-! Full column rank gives an explicit reciprocal bound for the Gram
determinant. The bound depends only on the given rectangular matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGramRank

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_of_nonzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open SpreadOrthogonalProjector (gram)
open TerminalRowWeightedGram (weighted_gram_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y b m : PTm n}

def denominator (A rows cols : PTm n) := rawDen (scalarDet (gram A rows cols) cols)

theorem lower_of_rank (s : Γ ⊢[PRAAx] shape Y b m) (h : Γ ⊢[PRAAx] rank Y b m ≐ m) :
    Γ ⊢[PRAAx] le one (denominator Y b m) ⋏
      lower (scalarDet (gram Y b m) m) one (denominator Y b m) :=
  .andI (raw_den_positive _) (lower_of_nonzero (scalar_det_canonical _ _)
    (scalar_det_nonzero_of_rank _ _ (weighted_gram_shape one Y b m zero) ((gram_rank_eq s).eqTrans h)))

theorem lower_of_equal {Z : PTm n} (s : Γ ⊢[PRAAx] shape Y b m)
    (h : Γ ⊢[PRAAx] rank Y b m ≐ m) (e : Γ ⊢[PRAAx] Y ≐ Z) :
    Γ ⊢[PRAAx] le one (denominator Y b m) ⋏
      lower (scalarDet (gram Z b m) m) one (denominator Y b m) := by
  have floor := lower_of_rank s h
  have eq : Γ ⊢[PRAAx] scalarDet (gram Y b m) m ≐ scalarDet (gram Z b m) m := by
    ipra_rw [e] using [GaussianScalarDeterminant.subst_scalarDet, SpreadOrthogonalProjector.subst_gram]
  exact .andI floor.andE₁ (GaussianRationalLowerBounds.lower_congr eq (.eqRefl _) (.eqRefl _) floor.andE₂)

#print axioms lower_of_rank
#print axioms lower_of_equal

end LeanProofs.IPRA.Analysis.GaussianGramRank
