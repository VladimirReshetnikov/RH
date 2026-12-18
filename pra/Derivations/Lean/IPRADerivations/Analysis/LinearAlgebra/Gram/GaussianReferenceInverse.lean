import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadGramRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse

/-! Compute the inverse of a reference Gram matrix directly from
a full column rank table. Its entry bound can be fixed before
selecting the root solver mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalSquareInverse (table right_identity left_identity subst_table)
open GaussianScalarIdentityDeterminant (identityEntries)
open SpreadOrthogonalProjector (gram gram_rank subst_gram)
open TerminalRowWeightedGram (weighted_gram_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (Y b m : PTm n) := table (gram Y b m) m
def height (Y b m : PTm n) := cap (inverse Y b m) m m

ipra_subst inverse [subst_table,subst_gram]
ipra_subst height [subst_cap]

theorem two_sided (Y b m : PTm n) (s : Γ ⊢[PRAAx] shape Y b m)
    (r : Γ ⊢[PRAAx] rank Y b m ≐ m) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct (gram Y b m) (inverse Y b m) m) m ⋏
      identityEntries (matrixProduct (inverse Y b m) (gram Y b m) m) m := by
  have h := gram_rank Y b m s r
  have g := weighted_gram_shape (Γ := Γ) one Y b m zero
  have t := GaussianRationalTransposeRank.full _ _ g h
  exact .andI (right_identity _ _ t) (left_identity _ _ g h t)

theorem bounded_inverse (Y b m : PTm n) (s : Γ ⊢[PRAAx] shape Y b m)
    (r : Γ ⊢[PRAAx] rank Y b m ≐ m) :
    Γ ⊢[PRAAx] le one (height Y b m) ⋏ entryBounds (inverse Y b m) m (height Y b m) ⋏
      identityEntries (matrixProduct (gram Y b m) (inverse Y b m) m) m := by
  have bound := square_cap (Γ := Γ) (inverse Y b m) m
  exact .andI bound.andE₁ (.andI bound.andE₂ (two_sided Y b m s r).andE₁)

#print axioms two_sided
#print axioms bounded_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (inverse height subst_inverse subst_height two_sided bounded_inverse)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
