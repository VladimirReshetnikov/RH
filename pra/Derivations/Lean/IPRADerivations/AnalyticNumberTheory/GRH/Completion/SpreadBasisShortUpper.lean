import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedApproximation
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisShortSquared
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SpreadBasisShortScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorClass

/-! Charge the diagonal of a supplemental column only for the rows in its active class. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalGeneratorFilling (filled)
open TerminalRowGramDiagonal (diagonalValue weighted_gram_diagonal_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filled_upper (F X C c b k v s j l H : PTm n)
    (h : Γ ⊢[PRAAx] corresponds X C c k v s j l)
    (hj : Γ ⊢[PRAAx] lt j v) (hl : Γ ⊢[PRAAx] lt l (s*c))
    (small : Γ ⊢[PRAAx] colBound (rightMap (matrix F b k) C b k s) b (rem l s) H) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (filled F X c b k v) (b*c) zero j) (natCode (b*(H*H))) := by
  have low : Γ ⊢[PRAAx] lt (rem l s) s :=
    (div_mod_at (Common.pos_of_one_le (OrderTactics.one_le_of_mul_left
      (le_trans (Common.one_le_succ _) hl)))).andE₂
  have e := (stacked_diagonal (matrix F b k) X C c b k v s j l h hj hl).eqSymm.eqTrans
    (weighted_gram_diagonal_value one (filled F X c b k v) (b*c) v zero j hj)
  exact scalar_upper _ _ (bound_congr e (.eqRefl _) (.eqRefl _) (diagonal_bound _ _ _ _ _ low small))

#print axioms filled_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
