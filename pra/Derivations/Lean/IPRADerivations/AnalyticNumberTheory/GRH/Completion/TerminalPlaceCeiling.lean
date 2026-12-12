import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingHeight

/-! One computable archimedean ceiling for the terminal height.
The remaining logarithmic comparison uses integer sums at the finite
places and the unscaled exponent of the ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceCeiling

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
open TerminalPlaceLog (support)
open TerminalPlacePrice (mesh)
open TerminalPlaceSchedule (balance charge support_of_horizon)
open TerminalSignedHeight (reading)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def top (D m : PTm n) (v : ZT n) :=
  pw (ceilingNumerator constantF (capRadius D v) (embed (normalize v D)) (ceilingClock D v)) m

def bottom (D m : PTm n) (v : ZT n) :=
  pw (ceilingDenominator constantF (capRadius D v) (embed (normalize v D)) (ceilingClock D v)) m

theorem prices (D m S : PTm n) (v : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let U := top D m v
    let V := bottom D m v
    Γ ⊢[PRAAx] source U V ⋏ realOrder logF constantF
      (GaussianPositiveRationalLogarithm.data (pw U S) (pw V S)) (embed (normalize (charge S m v) D)) := by
  intro U V
  have single := paid_ceiling_logarithm_order D one (ceilingClock D v) v hD (ceiling_clock_paid D v)
  have src : Γ ⊢[PRAAx] source U V := .andI
    (pw_one_le single.andE₁.andE₁ m) (pw_one_le single.andE₁.andE₂ m)
  exact .andI src (rational_logarithm_power_order U V S D _ hD src
    (rational_logarithm_power_order _ _ m D _ hD single.andE₁ single.andE₂))

theorem read (T C S m D M L : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (mesh T C m D) M)
    (h : Γ ⊢[PRAAx] support T C M L) (finite : Γ ⊢[PRAAx] balance T C S D M L v b) :
    Γ ⊢[PRAAx] le one (bottom D m v) ⋏
      reading T C S m (top D m v) (bottom D m v) D (binaryLength M) b := by
  have price := prices D m S v hD
  exact .andI price.andE₁.andE₂ (TerminalPlaceSchedule.read T C S m _ _ D M L v b
    hD hM h price.andE₁ price.andE₂ finite)

theorem fixed (T C S m D : PTm n) (v b : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let M := mesh T C m D
    (Γ ⊢[PRAAx] balance T C S D M (M*C) v b) →
    (Γ ⊢[PRAAx] le one (bottom D m v) ⋏
      reading T C S m (top D m v) (bottom D m v) D (binaryLength M) b) := by
  intro M finite
  exact read T C S m D M (M*C) v b hD (le_refl _) (support_of_horizon _ _ _ _ (le_refl _)) finite

#print axioms fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceCeiling
