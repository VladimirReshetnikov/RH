import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceCeiling
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext

/-!
# The sampled reading at rational rates below the exponential ceiling

`TerminalSignedHeight.reading T C S m U V D extra b` is one sampled comparison of the logarithm of
`U^S·(numerator product) / V^S·(denominator product)` with `m·S·b/D`. `TerminalPlaceCeiling.fixed`
derives it from the integer inequality `TerminalPlaceSchedule.balance` when `U` and `V` are the
`m`-th powers of the numerator and the denominator of the computable ceiling of `exp(v/D)`.

Statements for a sampled frame bound the roots by powers of rational rates and ask for the reading at
`U = A^m`, `V = B^m` with `A/B` such a rate (`rateReading`). This module shows that the same integer
balance suffices as soon as the rate does not exceed the ceiling:

* `rate_order`: if `A·Vc ≤ B·Uc`, where `Uc/Vc` is the ceiling of `exp(v/D)`, then the named
  logarithm of `A/B` is at most `(v+1)/D`. The logarithm is monotone
  (`GaussianPositiveRationalLogarithmOrder.logarithm_order`), the ceiling has logarithm at most
  `(v+1)/D` (`paid_ceiling_logarithm_order`), and the named order is transitive.
* `reading_of_rates`: under the same comparison, the balance at the exponent `v` gives the reading at
  `A^m`, `B^m`, at the precision of `TerminalPlaceCeiling.fixed`.
* `reading_member`: the same in a maximal consistent extension. The reading is a member as soon as
  `1 ≤ D`, the positivity of the rate, the comparison with the ceiling and the balance are members.

So the reading at rates is reduced to two finite statements: one comparison of natural numbers
between the rate and the ceiling, and one inequality between signed integers. Neither is proved here
for any particular rate or cap table.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateReading

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianPositiveRationalLogarithm (logF source)
open GaussianRootSchedule (binaryLength)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open TerminalCompletionCeilingHeight (ceilingClock ceiling_clock_paid)
open TerminalCompletionCeilingLogarithm
  (capRadius paid_ceiling_logarithm_order rational_logarithm_power_order)
open TerminalPlacePrice (mesh)
open TerminalPlaceSchedule (balance support_of_horizon)
open TerminalSignedHeight (reading)
open TerminalContext (Uses Consistent close)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

/-- The numerator of the computable ceiling of `exp(v/D)`. Its `m`-th power is
`TerminalPlaceCeiling.top D m v`. -/
def ceilingNum (D : PTm n) (v : ZT n) : PTm n :=
  ceilingNumerator constantF (capRadius D v) (embed (normalize v D)) (ceilingClock D v)

/-- The denominator of the computable ceiling of `exp(v/D)`. -/
def ceilingDen (D : PTm n) (v : ZT n) : PTm n :=
  ceilingDenominator constantF (capRadius D v) (embed (normalize v D)) (ceilingClock D v)

/-- A positive rational `A/B` that does not exceed the ceiling of `exp(v/D)` has logarithm at most
`(v+1)/D`. -/
theorem rate_order (A B D : PTm n) (v : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] source A B)
    (below : Γ ⊢[PRAAx] le (A*ceilingDen D v) (B*ceilingNum D v)) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData A B) (embed (normalize (v+ZT.ofNat one) D)) := by
  have single := paid_ceiling_logarithm_order D one (ceilingClock D v) v hD (ceiling_clock_paid D v)
  exact GaussianEulerPowerChartTimeOrder.order_trans logF logF constantF _ _ _
    (GaussianPositiveRationalLogarithmOrder.logarithm_order A B _ _ src single.andE₁ below)
    single.andE₂

/-- **The reading at rates below the ceiling.** If `A/B` does not exceed the ceiling of `exp(v/D)`,
the integer balance at the exponent `v` gives the sampled reading at `U = A^m`, `V = B^m`. -/
theorem reading_of_rates (T C S m D A B : PTm n) (v b : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] source A B)
    (below : Γ ⊢[PRAAx] le (A*ceilingDen D v) (B*ceilingNum D v)) :
    let M := mesh T C m D
    (Γ ⊢[PRAAx] balance T C S D M (M*C) v b) →
    (Γ ⊢[PRAAx] le one (pw B m) ⋏ reading T C S m (pw A m) (pw B m) D (binaryLength M) b) := by
  intro M finite
  have base := rate_order A B D v hD src below
  have power : Γ ⊢[PRAAx] source (pw A m) (pw B m) :=
    .andI (pw_one_le src.andE₁ m) (pw_one_le src.andE₂ m)
  have order := rational_logarithm_power_order (pw A m) (pw B m) S D _ hD power
    (rational_logarithm_power_order A B m D _ hD src base)
  exact .andI power.andE₂ (TerminalPlaceSchedule.read T C S m (pw A m) (pw B m) D M (M*C) v b hD
    (le_refl _) (support_of_horizon _ _ _ _ (le_refl _)) power order finite)

/-- **The reading at rates as a member of a maximal consistent extension.** The four statements
that `reading_of_rates` uses are members; so are the reading and the positivity of the denominator.
The exponent `v` and the rate may depend on the extension. -/
theorem reading_member {Ω : Set (Fm PTm n)} (max : Maximal Consistent Ω)
    (T C S m D A B : PTm n) (v b : ZT n)
    (hD : le one D ∈ Ω) (src : source A B ∈ Ω)
    (below : le (A*ceilingDen D v) (B*ceilingNum D v) ∈ Ω)
    (finite : balance T C S D (mesh T C m D) (mesh T C m D*C) v b ∈ Ω) :
    le one (pw B m) ∈ Ω ∧
      reading T C S m (pw A m) (pw B m) D (binaryLength (mesh T C m D)) b ∈ Ω := by
  let Δ : List (Fm PTm n) := [le one D, source A B, le (A*ceilingDen D v) (B*ceilingNum D v),
    balance T C S D (mesh T C m D) (mesh T C m D*C) v b]
  have use : Uses Ω Δ := by
    intro a ha
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have h : Δ ⊢[PRAAx] le one (pw B m) ⋏
      reading T C S m (pw A m) (pw B m) D (binaryLength (mesh T C m D)) b :=
    reading_of_rates T C S m D A B v b (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
      (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
  exact ⟨close max use h.andE₁, close max use h.andE₂⟩

#print axioms rate_order
#print axioms reading_of_rates
#print axioms reading_member

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateReading
