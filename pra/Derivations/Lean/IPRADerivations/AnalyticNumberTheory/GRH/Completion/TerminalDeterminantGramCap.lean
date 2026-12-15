import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal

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
    Γ ⊢[PRAAx] under A B D b := by
  have scaled : Γ ⊢[PRAAx] zle (a*ZT.ofNat D) (b*ZT.ofNat D) := by
    ipra_zle 𝔞 D*zsl hab
  have cmp : Γ ⊢[PRAAx] rationalLE (normalize a D) (normalize b D) :=
    RationalArithmetic.order_of_representations _ _ a b D D (normalize_preserves_value _ _ hD)
      (normalize_preserves_value _ _ hD) hD hD scaled
  have read (c : ZT n) : Γ ⊢[PRAAx] fstT (embed (normalize c D)) ≐ normalize c D :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hD))
  exact .andI h.andE₁ (order_trans _ _ _ _ _ _ h.andE₂
    (constant_order _ _ (rationalLE_congr (read a).eqSymm (read b).eqSymm cmp)))

/-- The argument of `TerminalDeterminantProduct.absolute_under`. It is
repeated so that this module does not rest on the determinant factors. -/
private theorem rational_under (q U V D : PTm n) (b : ZT n)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D b) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D b := by
  have src : Γ ⊢[PRAAx] source (zabs (numeratorOf q)) (denominatorOf q) :=
    .andI hq (RationalArgmin.denominator_positive q)
  have e := RationalEmbeddedBound.cleared_bound q U V rate.andE₁.andE₂ cap
  have cmp := logarithm_order _ _ _ _ src rate.andE₁ (le_congr (mul_comm _ _) (mul_comm _ _) e)
  exact .andI src (order_trans _ _ _ _ _ _ cmp rate.andE₂)

/-- The price of the product of the two caps with their column counts. -/
private theorem caps_under {a b c e D : PTm n} {α β : ZT n} (r k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β) :
    Γ ⊢[PRAAx] under (pw a r*pw c k) (pw b r*pw e k) D (ZT.ofNat r*α+ZT.ofNat k*β) :=
  TerminalRateProduct.product hD (TerminalRateProduct.power r hD left)
    (TerminalRateProduct.power k hD right)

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
      (ZT.ofNat r*α+ZT.ofNat (monus m r)*β) := by
  intro Q
  exact rational_under Q _ _ D _ hQ
    (framed_bounded w A H Y b m r x a b' c e hb hH hr left.andE₁.andE₂ right.andE₁.andE₂
      short aux)
    (caps_under r (monus m r) hD left right)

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
      (ZT.ofNat r*α+ZT.ofNat (monus m r)*β) := by
  intro Q
  exact rational_under Q _ _ D _ hQ
    (gram_bounded w H Y m r x a b c e hm hH hr left.andE₁.andE₂ right.andE₁.andE₂ short aux)
    (caps_under r (monus m r) hD left right)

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
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := certified_nonzero w L m x pos hL
  have hQ := (gram_matrix_value two (certified w L m x) Y m PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD (framed_under w (matrix L m m) (certified w L m x) Y m m s x
    a b c e D α β hm hD (certified_frame w L m x) hs hQ short aux left right) sum)

#print axioms under_weaken
#print axioms framed_under
#print axioms gram_under
#print axioms certified_under

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCap
