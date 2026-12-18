import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramReferenceInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation

/-! # A determinant bound for samples near a full-rank rectangle

Only the earlier rectangle needs a rank test. Its computed Gram
inverse gives both the required precision and the denominator of
the lower bound for every subsequent sample within that tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (gram)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation
  (entriesBounded entriesClose weighted_gram_entry_distances unit_weights_bounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianReferenceGram (height inverse bounded_inverse)
open GaussianScalarDeterminant (scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Y b m E R D : PTm n}

def sampleDemand (Y b m E R : PTm n) :=
  inverseDemand m (height Y b m) (b*(one*(E*R+R*E)))

def sampleDenominator (Y b m : PTm n) := two*detCap m (height Y b m)

theorem sampled_inverse (s : Γ ⊢[PRAAx] shape Y b m)
    (r : Γ ⊢[PRAAx] rank Y b m ≐ m)
    (hd : Γ ⊢[PRAAx] le (sampleDemand Y b m E R) D)
    (a : Γ ⊢[PRAAx] entriesBounded A b m R)
    (y : Γ ⊢[PRAAx] entriesBounded Y b m R)
    (e : Γ ⊢[PRAAx] entriesClose A Y b m E D) :
    Γ ⊢[PRAAx] rightInverseTest (gram A b m) (inverse Y b m) m (height Y b m) := by
  have d : Γ ⊢[PRAAx] le one D := le_trans (Common.one_le_succ _) hd
  have close := weighted_gram_entry_distances one A Y b m zero R one E D d a y e
    (unit_weights_bounded _ _)
  ipra_rcases bounded_inverse Y b m s r as ⟨pos,bound,id⟩
  exact reference_inverse _ _ _ _ _ _ _ hd close pos bound id

theorem sampled_floor (s : Γ ⊢[PRAAx] shape Y b m)
    (r : Γ ⊢[PRAAx] rank Y b m ≐ m)
    (hd : Γ ⊢[PRAAx] le (sampleDemand Y b m E R) D)
    (a : Γ ⊢[PRAAx] entriesBounded A b m R)
    (y : Γ ⊢[PRAAx] entriesBounded Y b m R)
    (e : Γ ⊢[PRAAx] entriesClose A Y b m E D) :
    Γ ⊢[PRAAx] le one (sampleDenominator Y b m) ⋏
      lower (scalarDet (gram A b m) m) one (sampleDenominator Y b m) :=
  .andI (Common.one_le_mul _ _ Common.one_le_two (le_add_left _ _))
    (inverse_floor _ _ _ _ (sampled_inverse s r hd a y e))

#print axioms sampled_inverse
#print axioms sampled_floor

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
