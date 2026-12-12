import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingHeight
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder

/-! Compare a positive rational rate with a computed exponential
ceiling using an upper bound for its logarithm. The exponent can
have either sign. The last comparison is exact integer arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (cross_refl cross_symm)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack transport)
open GaussianPositiveRationalLogarithm (logF data source radius fraction scalar_represents)
open GaussianSignedRealExponentialOrder (expF)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper upper_congr upper_two_errors_same order_of_upper_zero)
open TerminalCompletionCeilingHeight (ceilingClock ceiling_clock_paid)
open TerminalCompletionCeilingLogarithm (capRadius paid_ceiling_logarithm_order)
open TerminalCrossCeiling (numerator denominator)
open private constant_real from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingLogarithm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "expData" => GaussianRealExponentialPositiveRepresentative.originalData

def top (D : PTm n) (a : ZT n) := numerator D (ceilingClock D a) a
def bottom (D : PTm n) (a : ZT n) := denominator D (ceilingClock D a) a

def under (A B D : PTm n) (a : ZT n) :=
  source A B ⋏ realOrder logF constantF (data A B) (embed (normalize a D))

theorem paid (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under (top D a) (bottom D a) D (a+ZT.ofNat one) :=
  paid_ceiling_logarithm_order D one _ a hD (ceiling_clock_paid D a)

theorem ceiling (D : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] realOrder expF constantF (expData (normalize a D))
      (fraction (top D a) (bottom D a)) := by
  let x := embed (normalize a D)
  exact (GaussianNamedExponentialCeiling.exponential_ceiling_order constantF
    (capRadius D a) x (ceilingClock D a)
    (GaussianGammaFiniteApproximantName.exponential_input _ _ (constant_regular x))
    (constant_real _)).andE₂

theorem below (A B D : PTm n) (a : ZT n) (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] realOrder constantF expF (fraction A B) (expData (normalize a D)) := by
  have real : Γ ⊢[PRAAx] GaussianSignedNameExponentialOrder.realSamples logF (data A B) := by
    ipra_enter
    simpa only [Syn.shift,GaussianPositiveRationalLogarithm.subst_data,GaussianPositiveRationalLogarithm.sample]
      using Prf.andI (GaussianPositiveRationalLogarithm.sample_canonical (Γ := Γ.map Fm.shift)
        (var 0) (Syn.shift A) (Syn.shift B))
        (GaussianPositiveRationalLogarithm.sample_axis (var 0) (Syn.shift A) (Syn.shift B))
  let x := embed (normalize a D)
  have hx := GaussianGammaFiniteApproximantName.exponential_input (Γ := Γ) constantF x (constant_regular x)
  have e := GaussianNamedExponentialRealOrder.exponential_order logF constantF (radius A B)
    (capRadius D a) (data A B) x (GaussianPositiveRationalLogarithm.exponential_input _ _ h.andE₁)
    hx real (constant_real _) h.andE₂
  exact transport _ _ _ _ _ _ _ _
    (cross_symm _ _ _ _ (GaussianPositiveRationalLogarithm.exponential_fraction A B h.andE₁))
    (cross_refl _ _ (GaussianRadiusExponentialName.name_regular _ _ _ hx)) e

theorem exact_fraction (A B C E : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] realOrder constantF constantF (fraction A B) (fraction C E)) :
    Γ ⊢[PRAAx] le (A*E) (C*B) := by
  let x := fraction A B
  let y := fraction C E
  let p := precision (fstT x) (fstT y) one two
  have near : Γ ⊢[PRAAx] upper (fstT x) (fstT y) two (unit p) :=
    upper_two_errors_same (unit_positive p) (upper_congr (congrFst (constant_at p x))
      (congrFst (constant_at p y)) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p h))
  have slack : Γ ⊢[PRAAx] upperSlack (fstT x) (fstT y) zero one two p :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) near
  have order := order_of_upper_zero (le_refl one) (remove_upper_slack _ _ _ _ _ slack)
  exact le_congr (mul_comm _ _) (.eqRefl _) (GaussianRationalMetric.comparison_to_cleared
    _ _ _ _ _ _ (scalar_represents A B hb) (scalar_represents C E he) order)

theorem fits (A B D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] le (A*bottom D a) (top D a*B) :=
  exact_fraction _ _ _ _ h.andE₁.andE₂ (paid D a hD).andE₁.andE₂
    (order_trans _ _ _ _ _ _ (below _ _ _ _ h) (ceiling _ _))

#print axioms paid
#print axioms fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCeiling
