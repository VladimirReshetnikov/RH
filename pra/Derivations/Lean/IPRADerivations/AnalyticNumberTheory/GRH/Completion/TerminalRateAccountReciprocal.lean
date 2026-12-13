import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountShort
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderLinear
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.Euler.PositiveAxis.UnitTime.Logarithms.GaussianEulerUnitLogarithmicTime
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations

/-! Turn a lower rectangle for a positive logarithm into an upper bound on its reciprocal logarithm, with the negative numerator in the rate convention. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (cross_symm cross_trans cross_data_congr)
open GaussianGammaCanonicalExponent (constant_regular)
open GaussianEulerDecayFactorBounds (negative_constant_cross fraction_is_radius_point)
open GaussianEulerDecayOrder (signed_time_embedding signedTime)
open GaussianNamedRealOrderTransport (transport)
open GaussianHarmonicLogarithmName (cross_original)
open GaussianPositiveRationalLogarithm (source)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed_congr)
open TerminalRateCeiling (under)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_rectangle (a c : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] under a (a+c) (a+c) (-ZT.ofNat c) := by
  let b := a+c
  have hb := le_trans ha (le_add_right a c)
  have hs : Γ ⊢[PRAAx] source b a := .andI hb ha
  have ht : Γ ⊢[PRAAx] source a b := .andI ha hb
  have low := (GaussianStirlingMultiplicativeBoundsLog.logarithm_rectangles a c ha).andE₁
  have harmonic := transport _ _ _ _ _ _ _ _
    (GaussianExponentialConstantPowers.constant_cross_congr _ _ (fraction_is_radius_point c b hb).eqSymm)
    (cross_original b a hs) low
  have high := GaussianNamedRealOrderLinear.negative_order _ _ _ _
    (constant_regular _) (GaussianHarmonicLogarithmName.name_regular b a hs) harmonic
  have inverse := cross_trans _ _ _ _ _ _ (cross_original a b ht)
    (cross_symm _ _ _ _ (GaussianEulerUnitLogarithmicTime.harmonic_negative_cross b a hs))
  have eq : Γ ⊢[PRAAx] signedTime c b ≐ normalize (-ZT.ofNat c) b :=
    RationalFiniteSum.canonical_equal _ _ _ _ b b (RationalArithmetic.negative_guard _)
      (RationalNormalForm.normalize_well_formed _ _ hb)
      (RationalRepresentations.represents_negative _ _ _ (normalize_preserves_value _ _ hb))
      (normalize_preserves_value _ _ hb) hb hb (by apply ZT.derive; rfl)
  have rhs := cross_data_congr _ _ _ _ _ _ (.eqRefl _)
    ((signed_time_embedding c b hb).eqSymm.eqTrans (embed_congr eq)) (negative_constant_cross c b hb)
  exact .andI ht (transport _ _ _ _ _ _ _ _ inverse rhs high)

theorem reciprocal_power (D j : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under (pw one (two*j)) (pw (one+one) (two*j)) D (-ZT.ofNat (D*j)) := by
  have hp := le_add_right (Γ := Γ) (one : PTm n) one
  exact TerminalRateProduct.change_scale hp hd
    (TerminalRateProduct.power (two*j) hp (reciprocal_rectangle one one (le_refl one)))
    (by
      apply ZT.derive
      ipra_simps
      ring)

#print axioms reciprocal_rectangle
#print axioms reciprocal_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
