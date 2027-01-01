import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDualSolver
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound

/-! The coefficient system has m columns for each input column and
d + 1 rows for each output row. Regularity bounds these two sizes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open GaussianRationalRankRowBound (rank_le_rows)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m Q d b k : PTm n}

theorem regular_size (h : Γ ⊢[PRAAx] regular F m Q d b k) :
    Γ ⊢[PRAAx] le (k*m) (b*succ d) :=
  le_congr h (.eqRefl _) (rank_le_rows (matrix (system F m Q d b k) _ _) _ _)

theorem regular_rows (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] regular F m Q d b k) : Γ ⊢[PRAAx] le one b :=
  OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_mul k m hk hm) (regular_size h))

#print axioms regular_size
#print axioms regular_rows

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
