import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalLongFormBudget
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicHeightFromRootProducts
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmSign
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # The additive height row from the full-rank norm product formula

The original monic multiplication matrix supplies one nonzero
rational norm. Its checked finite-place and root-product bounds give
a positive rational product at least one. Read that product's
logarithm with a paid finite error, and cancel the common field degree
and valuation scale to reach the original signed height row.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionNormHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (capDenominator subst_capDenominator numeratorProduct denominatorProduct powerCaps)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRationalLogarithm (sample)
open GaussianPositiveRationalLogarithmSign (original_logarithm_nonnegative)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open PolynomialBisection (zle_congr zle_scale_cancel)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalMonicScalarNorm (norm multiplicationMatrix embeddedMatrix norm_nonzero_of_full_rank)
open RationalMonicFiniteHeight (primeCertificates)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf)
open RationalValueBounds (upper upper_triangle upper_mono)
open TerminalLongFormBudget (completionCost heightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normHeightNumerator (T C S m U : PTm n) : PTm n :=
  pw U S*numeratorProduct (powerCaps T C m) C

def normHeightDenominator (T C S m V : PTm n) : PTm n :=
  pw V S*denominatorProduct (powerCaps T C m) C

private theorem denominator_product_positive (T C : PTm n) :
    Γ ⊢[PRAAx] le one (denominatorProduct T C) := by
  let f : PTm 2 := capDenominator (var 1) (var 0)
  change Γ ⊢[PRAAx] le one (ap2 (prodF f) C T)
  refine prod_one_le_bounded f T C (.allI (.impI ?_))
  simpa only [f, inst2, subst_capDenominator, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero,
    capDenominator, PTm.subst_succ, subst_sndT, LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry] using Common.one_le_succ (sndT (LeanProofs.IPRA.Foundations.MasterCertificate.entry
      (Syn.shift T) (var 0)))

/-- A paid reading of the actual log of a positive rational at least
one gives the corresponding signed inequality at scale `D`. -/
theorem paid_log_nonnegative (U V p D factor E allowance : PTm n) (a : ZT n)
    (hV : Γ ⊢[PRAAx] le one V) (hUV : Γ ⊢[PRAAx] le V U) (hD : Γ ⊢[PRAAx] le one D)
    (hFactor : Γ ⊢[PRAAx] le one factor)
    (pay : Γ ⊢[PRAAx] le (D+E*unit p) ((factor*allowance)*unit p))
    (read : Γ ⊢[PRAAx] upper (fstT (sample p U V)) (normalize (ZT.ofNat factor*a) D) E D) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (a+ZT.ofNat allowance) := by
  let v := ZT.ofNat factor*a
  let q := normalize v D
  have hLog := original_logarithm_nonnegative U V p (.andI (le_trans hV hUV) hV) hUV
  have add := upper_triangle (natCode zero) _ q one (unit p) E D hLog read
  have bounded : Γ ⊢[PRAAx] upper (natCode zero) q (factor*allowance) D :=
    upper_mono _ _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive p) hD) add
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right D pay))
  have signed := RationalRepresentedUpper.to_signed _ _ (ZT.ofNat zero) v one D (factor*allowance) D
    (natCode_represents zero) (normalize_preserves_value v D hD) bounded
  apply zle_scale_cancel hFactor
  apply zle_scale_cancel hD
  refine zle_congr ?_ ?_ signed
  all_goals
    simp only [v, RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring

def completionHeightDifference (N level levelNumerator r v H loss vp vm gp gm idx : PTm n) : ZT n :=
  ⟨vp+two*idx+completionCost N level levelNumerator r v+v*(levelNumerator+loss)+two*r*gm,
   v*H+two*r*gp+vm⟩

/-- The literal nonzero norm of the full-rank multiplication matrix gives
the original additive height inequality after a paid logarithm query.
The cofactor degrees, prime cutoff, and valuation scale remain explicit. -/
theorem height_budget_of_full_rank_norm (F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (hv : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K)
    (pay : Γ ⊢[PRAAx] le (D+E*unit p) (((m*S)*err)*unit p))
    (read : Γ ⊢[PRAAx] upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
      (normalize (ZT.ofNat (m*S)*completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx) D) E D) :
    Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H loss vp vm gp gm idx err := by
  have mass := RationalDeterminantPrimeProduct.determinant_numerator_positive (multiplicationMatrix F G m) m
    (norm_nonzero_of_full_rank F G m rank)
  have product := RationalMonicHeightFromRootProducts.norm_height F G T W C S m U V K
    hm hv mass coverage places roots
  have positive : Γ ⊢[PRAAx] le one (normHeightDenominator T C S m V) :=
    Common.one_le_mul _ _ (pw_one_le hv S) (denominator_product_positive (powerCaps T C m) C)
  have sign := paid_log_nonnegative (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)
    p D (m*S) E err _ positive product hD (Common.one_le_mul m S hm hs) pay read
  unfold heightBudget
  change Γ ⊢[PRAAx] le (zero+(v*H+two*r*gp+vm+zero))
    (vp+two*idx+completionCost N level levelNumerator r v+v*(levelNumerator+loss)+two*r*gm+err+zero) at sign
  exact le_congr (by ipra_ring) (by ipra_ring) sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionNormHeight
