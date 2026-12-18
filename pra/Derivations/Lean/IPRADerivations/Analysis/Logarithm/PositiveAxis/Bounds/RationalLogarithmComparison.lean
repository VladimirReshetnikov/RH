import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmReciprocal

/-! # Comparing a rational product with its rounded factors

An upper bound on the logarithm of a fraction at least one is
nonnegative. Applying this to a product with a reciprocal compares
two signed integer prices without an equality test on real numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval (loN loD loD_pos)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (upperSlack remove_upper_slack)
open PolynomialBisection (zle_scale_cancel)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalValueBounds (upper upper_congr upper_two_errors_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b D : PTm n} {z : ZT n}

theorem constant_upper {x y : PTm n} (h : Γ ⊢[PRAAx] realOrder constantF constantF x y) :
    Γ ⊢[PRAAx] upper (fstT x) (fstT y) zero one := by
  let p := GaussianNamedRealOrderTransport.precision (fstT x) (fstT y) one two
  have near : Γ ⊢[PRAAx] upper (fstT x) (fstT y) two (unit p) :=
    upper_two_errors_same (unit_positive p) (upper_congr (congrFst (constant_at p x))
      (congrFst (constant_at p y)) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p h))
  have slack : Γ ⊢[PRAAx] upperSlack (fstT x) (fstT y) zero one two p :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) near
  exact remove_upper_slack _ _ _ _ _ slack

private theorem positive_of_comparison {x y : PTm n} (hy : Γ ⊢[PRAAx] le one y)
    (cmp : Γ ⊢[PRAAx] zle (RationalRepresentedUpper.left (ZT.ofNat x) D one)
      (RationalRepresentedUpper.right z y D zero one)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) z := by
  apply zle_scale_cancel hy
  dsimp only [RationalRepresentedUpper.left,RationalRepresentedUpper.right] at cmp
  ipra_zle zsl cmp + 𝔞 (x*D)

theorem under_nonnegative (hd : Γ ⊢[PRAAx] le one D) (hab : Γ ⊢[PRAAx] le b a)
    (h : Γ ⊢[PRAAx] under a b D z) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) z := by
  let L := loN a b zero
  let den := loD a b zero
  have hq := Common.one_le_of_pos (loD_pos h.andE₁.andE₂ hab zero)
  have low := robin_log_lower a b zero h.andE₁.andE₂ hab
  have cap := constant_upper (order_trans _ _ _ _ _ _ low h.andE₂)
  have hl : Γ ⊢[PRAAx] fstT (embed (RationalCubeMidpoint.fraction L den)) ≐
      RationalCubeMidpoint.fraction L den :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hq))
  have hr : Γ ⊢[PRAAx] fstT (embed (normalize z D)) ≐ normalize z D :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hd))
  have cmp := RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _
    (RationalCubeMidpoint.fraction_represents L den hq) (normalize_preserves_value z D hd)
    (upper_congr hl hr (.eqRefl _) (.eqRefl _) cap)
  exact positive_of_comparison hq cmp

theorem under_compare {c d : PTm n} {w : ZT n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under a b D z) (inv : Γ ⊢[PRAAx] under d c D w)
    (leq : Γ ⊢[PRAAx] le (c*b) (a*d)) :
    Γ ⊢[PRAAx] zle (-w) z := by
  have eq := le_congr (mul_comm _ _) (.eqRefl _) leq
  ipra_zle zsl (under_nonnegative hd eq (product hd h inv))

#print axioms constant_upper
#print axioms under_nonnegative
#print axioms under_compare

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
