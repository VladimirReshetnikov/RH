import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingLogarithm
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionHeightLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! # The computed archimedean cap in the full-rank height comparison

The root-product cap is the degree power of the same ceiling that
bounds each original cross-completion determinant. The valuation scale
raises this rational once more. The finite-place logarithm uses the
remaining signed budget at the original common denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionCeilingHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (powerCaps numeratorProduct denominatorProduct)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (addF addData)
open GaussianNameEquivalence (cross_refl)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianPositiveRationalLogarithm (source logF name_regular)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalCompletionCeilingLogarithm
  (capRadius ceilingLogCost paid_completion_archimedean_logarithm rational_logarithm_power_order)
open TerminalCompletionExponential (completionExponent)
open TerminalCompletionHeightLogarithm (height_budget_of_full_rank_logarithm_sum)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalLongFormBudget (heightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

def archimedeanCharge (m S E : PTm n) (a : ZT n) : ZT n :=
  ZT.ofNat S*(ZT.ofNat m*(a+ZT.ofNat E))

abbrev ceilingClock (D : PTm n) (a : ZT n) : PTm n := RationalLogarithmRate.ceilingClock D a

/-- One original numerator unit is sufficient at this explicit clock. -/
theorem ceiling_clock_paid (D : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] le (ceilingLogCost D a*D) (one*unit (ceilingClock D a)) :=
  RationalLogarithmRate.ceiling_clock_paid D a

private theorem sum_with_remaining_charge (D : PTm n) (a b : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] add (normalize a D) (normalize (b-a) D) ≐ normalize b D := by
  have h := RationalRepresentations.represents_add _ _ _ _ _ _
    (normalize_preserves_value a D hD) (normalize_preserves_value (b-a) D hD)
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D*D) D (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hD) h
    (normalize_preserves_value b D hD) (GaussianRationalHorner.positive_product _ _ hD hD) hD
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem original_logarithm_charge_sum (A B C V D : PTm n) (a b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (arch : Γ ⊢[PRAAx] source A B) (fin : Γ ⊢[PRAAx] source C V)
    (ha : Γ ⊢[PRAAx] realOrder logF constantF (logData A B) (embed (normalize a D)))
    (hf : Γ ⊢[PRAAx] realOrder logF constantF (logData C V) (embed (normalize (b-a) D))) :
    Γ ⊢[PRAAx] realOrder (addF logF logF) constantF
      (addData (logData A B) (logData C V)) (embed (normalize b D)) := by
  let x := embed (normalize a D)
  let y := embed (normalize (b-a) D)
  let z := embed (normalize b D)
  have sum : Γ ⊢[PRAAx] GaussianRationalHorner.qadd x y ≐ z :=
    (RationalGaussianEmbedding.embed_add _ _).eqSymm.eqTrans
      (RationalGaussianEmbedding.embed_congr (sum_with_remaining_charge D a b hD))
  have upper := GaussianGammaEulerRationalLogOrder.add_order _ _ _ _ _ _ _ _ ha hf
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (cross_refl _ _ (GaussianNameArithmetic.add_fast _ _ _ _ (name_regular A B arch) (name_regular C V fin)))
    (GaussianNamedGammaHalfShift.constant_sum x y z sum) upper

/-- Supply the original archimedean term of the norm-height receiver
from the actual computed ceiling of the two completion charges. -/
theorem height_budget_of_paid_completion_ceiling
    (F G T W C S m K p D N level levelNumerator r v H loss vp vm gp gm idx E err k pCap capError : PTm n)
    (a e : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank
      (RationalMonicScalarNorm.embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt
      (RationalSupMetric.denominatorOf (RationalScalarPowerGaussianEmbedding.power (RationalMonicScalarNorm.norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] RationalMonicFiniteHeight.primeCertificates F G T W C S m)
    (paid : Γ ⊢[PRAAx] le (ceilingLogCost D (completionExponent k r a e)*D) (capError*unit pCap))
    (roots : let x := embed (normalize (completionExponent k r a e) D)
      let R := capRadius D (completionExponent k r a e)
      let Uc := ceilingNumerator constantF R x pCap
      let Vc := ceilingDenominator constantF R x pCap
      Γ ⊢[PRAAx] GaussianCharacteristicDeterminantProduct.rootProductBounds
        (RationalMonicScalarNorm.embeddedMatrix F G m) m (pw Uc m) (pw Vc m) K)
    (finite : Γ ⊢[PRAAx] source (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C))
    (finitePaid : let cap := archimedeanCharge m S capError (completionExponent k r a e)
      let total := ZT.ofNat (m*S)*completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx
      Γ ⊢[PRAAx] realOrder logF constantF
        (logData (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C))
        (embed (normalize (total-cap) D)))
    (payRead : Γ ⊢[PRAAx] le (two*D) (E*unit p))
    (pay : Γ ⊢[PRAAx] le (D+E*unit p) (((m*S)*err)*unit p)) :
    Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H loss vp vm gp gm idx err := by
  let A := completionExponent k r a e
  let x := embed (normalize A D)
  let R := capRadius D A
  let Uc := ceilingNumerator constantF R x pCap
  let Vc := ceilingDenominator constantF R x pCap
  let U := pw Uc m
  let V := pw Vc m
  have oneCap := paid_completion_archimedean_logarithm k r m D capError pCap a e hD paid
  have rootCap : Γ ⊢[PRAAx] source U V := GaussianHarmonicLogarithmPower.power_source Uc Vc m oneCap.andE₁
  have powerCap : Γ ⊢[PRAAx] source (pw U S) (pw V S) := GaussianHarmonicLogarithmPower.power_source U V S rootCap
  have arch := rational_logarithm_power_order U V S D (ZT.ofNat m*(A+ZT.ofNat capError)) hD rootCap oneCap.andE₂
  have total := original_logarithm_charge_sum _ _ _ _ D (archimedeanCharge m S capError A)
    (ZT.ofNat (m*S)*completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx)
    hD powerCap finite arch finitePaid
  exact height_budget_of_full_rank_logarithm_sum F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err
    hm hs rootCap.andE₂ hD rank coverage places roots powerCap finite payRead pay total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionCeilingHeight
