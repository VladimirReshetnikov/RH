import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound

/-! Price the logarithm of a Gram determinant by the prices of two
column caps. Hadamard's bound gives the product of the caps. The product
and power rules for `under` add their prices with the column counts, and
any larger exponent is allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianPositiveRationalLogarithm (source)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalMetric (bounded)
open GaussianScalarDeterminant (scalarDet)
open GaussianStirlingMultiplicativeBoundsLog (constant_order)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGaussianEmbedding (embed)
open RationalGramBound (ratio gram_bounded)
open RationalGramDiagonal (positiveWeights certified certified_frame certified_nonzero)
open RationalGramFrame (framed framed_bounded)
open RationalGramHadamard (weight)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- A logarithmic bound stays valid for every larger exponent. -/
theorem under_weaken {A B D : PTm n} {a b : ZT n} (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) (hab : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] under A B D b :=
  RationalLogarithmRate.under_weaken hD h hab

/-- The argument of `TerminalDeterminantProduct.absolute_under`. It is
repeated so that this module does not rest on the determinant factors. -/
theorem rational_under (q U V D : PTm n) (b : ZT n)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D b) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D b :=
  RationalLogarithmRate.rational_under q U V D b hq cap rate

/-- If `D·log(a/b') ≤ α` and `D·log(c/e) ≤ β` for the caps of the framed
columns, then `D·log|Q| ≤ r·α+(m-r)·β` for `Q = det(Yᵀ H Y)`. -/
theorem framed_under (w : PTm 2) (A H Y b m r x a b' c e D : PTm n) (α β : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hr : Γ ⊢[PRAAx] le r m)
    (hQ : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H Y m) m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed A Y b m) b r x (ratio a b'))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed A Y b m) b m r x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b' D α) (right : Γ ⊢[PRAAx] under c e D β) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D
      (ZT.ofNat r*α+ZT.ofNat (monus m r)*β) :=
  RationalGramLogBound.framed_under w A H Y b m r x a b' c e D α β hb hD hH hr hQ short aux left right

/-- The same price in the coordinate case, where `det H` is the product
of the weights. -/
theorem gram_under (w : PTm 2) (H Y m r x a b c e D : PTm n) (α β : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x)
    (hr : Γ ⊢[PRAAx] le r m)
    (hQ : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H Y m) m))
    (short : Γ ⊢[PRAAx] shortColumns w (matrix Y m m) m r x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (matrix Y m m) m m r x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D
      (ZT.ofNat r*α+ZT.ofNat (monus m r)*β) :=
  RationalGramLogBound.gram_under w H Y m r x a b c e D α β hm hD hH hr hQ short aux left right

/-- The metric `Lᵀ D₀ L` with positive weights: the determinant `Q` of
`Yᵀ (Lᵀ D₀ L) Y` is not zero, and `D·log|Q| ≤ γ` for every `γ` above
the sum of the column prices. The caps bound the columns of `L Y`. -/
theorem certified_under (w : PTm 2) (L Y m s x a b c e D : PTm n) (α β γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le s m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m s x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m s x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β)
    (sum : Γ ⊢[PRAAx] zle (ZT.ofNat s*α+ZT.ofNat (monus m s)*β) γ) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ :=
  RationalGramLogBound.certified_under w L Y m s x a b c e D α β γ hm hD hs pos hL hY short aux left right sum

#print axioms under_weaken
#print axioms framed_under
#print axioms gram_under
#print axioms certified_under

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCap
