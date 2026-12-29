import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CompensatedLiftAndSampledWitness
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmSign
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmGap
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicHeightFromRootProducts
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalStrictFractions
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Combinatorics.FactorialGrowth
import IPRADerivations.Foundations.HeightBudgetsAndVolumeCancellation

/-! # Monic norm heights, Gram rate budgets, and scaled-jet monotonicity

Extracts and generalizes to arbitrary arity `n` strictly outside `GRH/` with
zero `GRH/` imports:
1. `fact_mul_fact_le_fact_add`, `scaledJet_mono`, `scaledJet_add_le`
   (`TerminalRateJetLower.{factorial, mono, combined}`).
2. `rateCap`, `raised_rate_gap`, `strict_raised_rateCap`
   (`TerminalRateMargin.{cap, gap, strict_cap}`).
3. `GramRates`, `GramRates.aggregate_under`, `HeightBudget.toGramRates`,
   `HeightBudget.toGramRates_positive`, `HeightBudget.toGramRates_under_padded_arch`,
   and `HeightBudget.toGramRates_fits_padded_arch`
   (`TerminalRateProduct.aggregate`, `TerminalRateBudget.{rates, positive, affordable}`).
4. `normHeightNumerator`, `normHeightDenominator`, `normHeightDenominator_pos`,
   `paid_log_nonnegative`, `height_budget_of_full_rank_norm`
   (`TerminalCompletionNormHeight`), and `lower_volume_of_full_rank_norm`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic
  (harmonicLogNumerator harmonic_log_numerator_mono harmonic_log_numerator_mul_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (capDenominator denominatorProduct numeratorProduct powerCaps subst_capDenominator)
open LeanProofs.IPRA.Combinatorics.FactorialGrowth (fact_mono)
open LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (HeightBudget budgetScale budgetScale_pos completionHeightDifference padded_arch_price_eq
   raisedTarget rateTotal targetAt targetCharge)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SignedPriceAccounting (zle_cancel_pos_left)
open LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets
  (completionCost heightBudget lowerVolume lower_volume_of_height_and_index rankFactor)
open CompensatedLiftAndSampledWitness (scaledJet)
open GammaEulerMesh (factorial_positive)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRationalLogarithm (sample)
open GaussianPositiveRationalLogarithmSign (original_logarithm_nonnegative)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open Products (fact)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalLogarithmRate (bottom change_scale fits gap paid product top under)
open RationalMonicFiniteHeight (primeCertificates)
open RationalMonicScalarNorm (embeddedMatrix multiplicationMatrix norm norm_nonzero_of_full_rank)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf)
open RationalValueBounds (crossLeft strict_fractions upper upper_mono upper_triangle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zlt_zero_of_one_le {w : PTm n} (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SignedPriceAccounting.zlt (ZT.ofNat zero) (ZT.ofNat w) := by
  unfold LeanProofs.IPRA.Foundations.SignedPriceAccounting.zlt
  ipra_zle sl hw

-- ============================================================================
-- Section 1: Factorial supermultiplicativity and scaled-jet monotonicity
-- ============================================================================

theorem fact_mul_fact_le_fact_add (a w : PTm n) :
    Γ ⊢[PRAAx] le (fact a * fact w) (fact (a + w)) := by
  ipra_induct_upto w (by trivial) using [fact]
  · exact le_congr ((congrMul (.eqRefl _) (fact_zero zero)).eqTrans
      (Common.mul_one_right (fact a))).eqSymm (congrAp2 factF (add_zero a).eqSymm (.eqRefl _)) (le_refl _)
  · ipra_step [ih, _hi]
    ipra_scope i sh Δ shifting [a]
    have next : Δ ⊢[PRAAx] le (succ i) (succ (a' + i)) := by ipra_le!
    have left : Δ ⊢[PRAAx] fact a' * fact (succ i) ≐ fact a' * fact i * succ i :=
      (congrMul (.eqRefl _) (fact_succ _ _)).eqTrans (mul_assoc _ _ _).eqSymm
    have right : Δ ⊢[PRAAx] fact (a' + succ i) ≐ fact (a' + i) * succ (a' + i) :=
      (congrAp2 factF (add_succ _ _) (.eqRefl _)).eqTrans (fact_succ _ _)
    exact le_congr left.eqSymm right.eqSymm (Common.mul_le_mul ih next)

theorem scaledJet_mono (M L E V a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (scaledJet M L E V a) (scaledJet M L E V b) :=
  add_le_add₂
    (mul_le_mul_left E (harmonic_log_numerator_mono (fact_mono h)))
    (mul_le_mul_right V h)

theorem scaledJet_add_le (M L E V a w l : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M * (fact a * fact w)) L)
    (len : Γ ⊢[PRAAx] le (a + w) l) :
    Γ ⊢[PRAAx] le (scaledJet M L E V a + scaledJet M L E V w) (scaledJet M L E V l) := by
  have hadd : Γ ⊢[PRAAx]
      le (harmonicLogNumerator M (fact a) (fact L) + harmonicLogNumerator M (fact w) (fact L))
        (harmonicLogNumerator M (fact a * fact w) (fact L)) :=
    (harmonic_log_numerator_mul_bounds hM (factorial_positive a) (factorial_positive w) paid).andE₁
  have hlog := le_trans hadd (harmonic_log_numerator_mono (le_trans (fact_mul_fact_le_fact_add a w) (fact_mono len)))
  dsimp only [scaledJet]
  ipra_le 𝔞 E * sl hlog + 𝔞 V * sl len

-- ============================================================================
-- Section 2: Strict gap for raised exponential rate caps
-- ============================================================================

def rateCap (D : PTm n) (a : ZT n) : PTm n :=
  normalize (ZT.ofNat (top D a)) (bottom D a)

theorem raised_rate_gap (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (top D a * bottom D (raisedTarget a)) (top D (raisedTarget a) * bottom D a) :=
  gap D a hD

theorem strict_raised_rateCap (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (crossLeft (rateCap D a) (rateCap D (raisedTarget a)))
      (crossLeft (rateCap D (raisedTarget a)) (rateCap D a)) :=
  strict_fractions (paid D a hD).andE₁.andE₂ (paid D (raisedTarget a) hD).andE₁.andE₂
    (raised_rate_gap D a hD)

-- ============================================================================
-- Section 3: `GramRates` aggregation and padded `HeightBudget` affordability
-- ============================================================================

/-- Four positive rational rate bounds for a Gram-determinant comparison. -/
structure GramRates (n : ℕ) where
  selectedNum : PTm n
  selectedDen : PTm n
  shortNum : PTm n
  shortDen : PTm n
  gammaNum : PTm n
  gammaDen : PTm n
  volumeNum : PTm n
  volumeDen : PTm n

namespace GramRates

variable (z : GramRates n)

def positive : Fm PTm n :=
  le one z.selectedDen ⋏ le one z.shortDen ⋏ le one z.gammaDen ⋏ le one z.volumeDen

def amount (k r A C : PTm n) : PTm n := A * pw C (monus k r)

def gramNum (k r : PTm n) : PTm n := amount k r z.selectedNum z.shortNum
def gramDen (k r : PTm n) : PTm n := amount k r z.selectedDen z.shortDen
def numerator (k r : PTm n) : PTm n := z.gramNum k r * pw z.gammaNum (monus k r) * z.volumeNum
def denominator (k r : PTm n) : PTm n := z.gramDen k r * pw z.gammaDen (monus k r) * z.volumeDen

theorem aggregate_under (k r D : PTm n) (a b g v : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (cov : Γ ⊢[PRAAx] under z.selectedNum z.selectedDen D a)
    (aux : Γ ⊢[PRAAx] under z.shortNum z.shortDen D b)
    (gamma : Γ ⊢[PRAAx] under z.gammaNum z.gammaDen D g)
    (volume : Γ ⊢[PRAAx] under z.volumeNum z.volumeDen D v) :
    Γ ⊢[PRAAx] under (z.numerator k r) (z.denominator k r) D (rateTotal (monus k r) a b g v) :=
  product hD (product hD (product hD cov (RationalLogarithmRate.power _ hD aux))
    (RationalLogarithmRate.power _ hD gamma)) volume

end GramRates

def toGramRates (b : HeightBudget n) (D u : PTm n) : GramRates n :=
  let A := budgetScale D u
  let numAt (a : ZT n) := top A (targetAt u a)
  let denAt (a : ZT n) := bottom A (targetAt u a)
  ⟨numAt b.covolume, denAt b.covolume, numAt b.short, denAt b.short,
   numAt b.gammaArch, denAt b.gammaArch, numAt b.volumeArch, denAt b.volumeArch⟩

theorem toGramRates_positive (b : HeightBudget n) (D u : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (toGramRates b D u).positive := by
  have hA := budgetScale_pos D u hD
  have pos (a : ZT n) := (paid _ (targetAt u a) hA).andE₁.andE₂
  exact .andI (pos b.covolume) (.andI (pos b.short) (.andI (pos b.gammaArch) (pos b.volumeArch)))

theorem toGramRates_under_padded_arch (b : HeightBudget n) (k r D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    let u := monus k r
    let z := toGramRates b D u
    Γ ⊢[PRAAx] under (z.numerator k r) (z.denominator k r) D (b.padded.arch u) := by
  intro u z
  have hA := budgetScale_pos D u hD
  have up (e : ZT n) := paid (budgetScale D u) (targetAt u e) hA
  have issued := z.aggregate_under k r (budgetScale D u)
    (targetCharge u b.covolume) (targetCharge u b.short)
    (targetCharge u b.gammaArch) (targetCharge u b.volumeArch)
    hA (up _) (up _) (up _) (up _)
  exact change_scale hA hD issued (padded_arch_price_eq b D u)

theorem toGramRates_fits_padded_arch (b : HeightBudget n) (k r D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    let u := monus k r
    let z := toGramRates b D u
    Γ ⊢[PRAAx] le (z.numerator k r * bottom D (b.padded.arch u))
      (top D (b.padded.arch u) * z.denominator k r) :=
  fits _ _ D (b.padded.arch (monus k r)) hD (toGramRates_under_padded_arch b k r D hD)

-- ============================================================================
-- Section 4: Full-rank monic norm height budget and lower-volume bridge
-- ============================================================================

def normHeightNumerator (T C S m U : PTm n) : PTm n :=
  pw U S * numeratorProduct (powerCaps T C m) C

def normHeightDenominator (T C S m V : PTm n) : PTm n :=
  pw V S * denominatorProduct (powerCaps T C m) C

theorem normHeightDenominator_pos (T C S m V : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le one (normHeightDenominator T C S m V) := by
  have hprod : Γ ⊢[PRAAx] le one (denominatorProduct (powerCaps T C m) C) := by
    let f : PTm 2 := capDenominator (var 1) (var 0)
    refine prod_one_le_bounded f (powerCaps T C m) C (.allI (.impI ?_))
    simpa only [f, inst2, subst_capDenominator, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero,
      capDenominator, PTm.subst_succ, subst_sndT, subst_entry] using
      Common.one_le_succ (sndT (entry (Syn.shift (powerCaps T C m)) (var 0)))
  exact Common.one_le_mul _ _ (pw_one_le hv S) hprod

/-- A paid reading of the actual logarithm of `U / V ≥ 1` gives `0 ≤ a + allowance`. -/
theorem paid_log_nonnegative (U V p D factor E allowance : PTm n) (a : ZT n)
    (hV : Γ ⊢[PRAAx] le one V) (hUV : Γ ⊢[PRAAx] le V U) (hD : Γ ⊢[PRAAx] le one D)
    (hFactor : Γ ⊢[PRAAx] le one factor)
    (pay : Γ ⊢[PRAAx] le (D + E * unit p) ((factor * allowance) * unit p))
    (read : Γ ⊢[PRAAx] upper (fstT (sample p U V)) (normalize (ZT.ofNat factor * a) D) E D) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (a + ZT.ofNat allowance) := by
  let v := ZT.ofNat factor * a
  let q := normalize v D
  have hLog := original_logarithm_nonnegative U V p (.andI (le_trans hV hUV) hV) hUV
  have add := upper_triangle (natCode zero) _ q one (unit p) E D hLog read
  have bounded : Γ ⊢[PRAAx] upper (natCode zero) q (factor * allowance) D :=
    upper_mono _ _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive p) hD) add
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right D pay))
  have signed := RationalRepresentedUpper.to_signed _ _ (ZT.ofNat zero) v one D (factor * allowance) D
    (natCode_represents zero) (normalize_preserves_value v D hD) bounded
  apply zle_cancel_pos_left (zlt_zero_of_one_le hFactor)
  apply zle_cancel_pos_left (zlt_zero_of_one_le hD)
  refine IntOrder.zle_congr ?_ ?_ signed
  all_goals
    simp only [v, RationalRepresentedUpper.left, RationalRepresentedUpper.right,
      ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring

/-- The literal nonzero norm of a full-rank monic multiplication matrix yields `heightBudget`. -/
theorem height_budget_of_full_rank_norm
    (F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (hv : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K)
    (pay : Γ ⊢[PRAAx] le (D + E * unit p) (((m * S) * err) * unit p))
    (read : Γ ⊢[PRAAx] upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
      (normalize (ZT.ofNat (m * S) * completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx) D) E D) :
    Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H loss vp vm gp gm idx err := by
  have mass := RationalDeterminantPrimeProduct.determinant_numerator_positive (multiplicationMatrix F G m) m
    (norm_nonzero_of_full_rank F G m rank)
  have product := RationalMonicHeightFromRootProducts.norm_height F G T W C S m U V K
    hm hv mass coverage places roots
  have positive := normHeightDenominator_pos T C S m V hv
  have sign := paid_log_nonnegative (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)
    p D (m * S) E err _ positive product hD (Common.one_le_mul m S hm hs) pay read
  unfold heightBudget
  change Γ ⊢[PRAAx] le (zero + (v * H + two * r * gp + vm + zero))
    (vp + two * idx + completionCost N level levelNumerator r v +
      v * (levelNumerator + loss) + two * r * gm + err + zero) at sign
  exact le_congr (by ipra_ring) (by ipra_ring) sign

/-- Chains `height_budget_of_full_rank_norm` directly with
`SignedVolumeAndCompletionBudgets.lower_volume_of_height_and_index`. -/
theorem lower_volume_of_full_rank_norm
    (F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (hv : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank_frac : Γ ⊢[PRAAx] le (rankFactor N level * v) ((rankFactor N level + one) * r))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator loss)
    (indexPay : Γ ⊢[PRAAx] le idx (num 3 * v * loss))
    (rank : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K)
    (pay : Γ ⊢[PRAAx] le (D + E * unit p) (((m * S) * err) * unit p))
    (read : Γ ⊢[PRAAx] upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
      (normalize (ZT.ofNat (m * S) * completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx) D) E D) :
    Γ ⊢[PRAAx] lowerVolume r v H loss vp vm gp gm err :=
  lower_volume_of_height_and_index N level levelNumerator r v H loss vp vm gp gm idx err
    hrv rank_frac levelPay indexPay
    (height_budget_of_full_rank_norm F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err
      hm hs hv hD rank coverage places roots pay read)

#print axioms fact_mul_fact_le_fact_add
#print axioms scaledJet_mono
#print axioms scaledJet_add_le
#print axioms raised_rate_gap
#print axioms strict_raised_rateCap
#print axioms GramRates.aggregate_under
#print axioms toGramRates_positive
#print axioms toGramRates_under_padded_arch
#print axioms toGramRates_fits_padded_arch
#print axioms normHeightDenominator_pos
#print axioms paid_log_nonnegative
#print axioms height_budget_of_full_rank_norm
#print axioms lower_volume_of_full_rank_norm

end LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
