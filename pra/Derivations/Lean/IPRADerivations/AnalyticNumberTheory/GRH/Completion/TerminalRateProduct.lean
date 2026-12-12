import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer

/-! Add the four logarithmic allowances with their literal
multiplicities. The two powers can have exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNamedRealOrderTransport (transport)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalCompletionCeilingLogarithm (rational_logarithm_power_order)
open TerminalCompletionHeightLogarithm (rational_logarithm_product)
open TerminalGramProducer (Rates)
open TerminalRateCeiling (under)
open private constant_sum from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionExponential

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product {A B C E D : PTm n} {a b : ZT n} (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] under A B D a) (right : Γ ⊢[PRAAx] under C E D b) :
    Γ ⊢[PRAAx] under (A*C) (B*E) D (a+b) := by
  have both := GaussianGammaEulerRationalLogOrder.add_order _ _ _ _ _ _ _ _ left.andE₂ right.andE₂
  exact .andI (.andI (Common.one_le_mul _ _ left.andE₁.andE₁ right.andE₁.andE₁)
    (Common.one_le_mul _ _ left.andE₁.andE₂ right.andE₁.andE₂))
    (transport _ _ _ _ _ _ _ _ (rational_logarithm_product _ _ _ _ left.andE₁ right.andE₁)
      (constant_sum D a b hD) both)

theorem power {A B D : PTm n} {a : ZT n} (k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] under (pw A k) (pw B k) D (ZT.ofNat k*a) :=
  .andI (GaussianHarmonicLogarithmPower.power_source A B k h.andE₁)
    (rational_logarithm_power_order A B k D a hD h.andE₁ h.andE₂)

theorem change_scale {A B C D : PTm n} {a b : ZT n}
    (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B C a)
    (eq : Γ ⊢[PRAAx] ZT.eq (a*ZT.ofNat D) (b*ZT.ofNat C)) :
    Γ ⊢[PRAAx] under A B D b := by
  have e := RationalFiniteSum.canonical_equal (normalize a C) (normalize b D) a b C D
    (RationalNormalForm.normalize_well_formed _ _ hC)
    (RationalNormalForm.normalize_well_formed _ _ hD)
    (normalize_preserves_value _ _ hC) (normalize_preserves_value _ _ hD) hC hD eq
  exact .andI h.andE₁ (transport _ _ _ _ _ _ _ _
    (GaussianNameEquivalence.cross_refl _ _ (GaussianPositiveRationalLogarithm.name_regular _ _ h.andE₁))
    (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ (RationalGaussianEmbedding.embed_congr e))
    h.andE₂)

def total (u : PTm n) (a b g v : ZT n) := a+ZT.ofNat u*b+ZT.ofNat u*g+v

theorem aggregate {Δ : List (Fm PTm 1)} (z : Rates) (k r D : PTm 1) (a b g v : ZT 1)
    (hD : Δ ⊢[PRAAx] le one D)
    (cov : Δ ⊢[PRAAx] under z.selectedNum z.selectedDen D a)
    (aux : Δ ⊢[PRAAx] under z.shortNum z.shortDen D b)
    (gamma : Δ ⊢[PRAAx] under z.gammaNum z.gammaDen D g)
    (volume : Δ ⊢[PRAAx] under z.volumeNum z.volumeDen D v) :
    Δ ⊢[PRAAx] under (z.numerator k r) (z.denominator k r) D (total (monus k r) a b g v) :=
  product hD (product hD (product hD cov (power _ hD aux)) (power _ hD gamma)) volume

#print axioms aggregate
#print axioms change_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProduct
