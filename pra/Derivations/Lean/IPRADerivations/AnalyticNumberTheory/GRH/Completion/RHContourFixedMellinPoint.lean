import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridPoint

/-! One spectral radius pays for the entire fixed right-strip mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourFixedMellinPoint

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (bounded_mono)
open DecayGridPoint (pointRadius point_ready)
open GaussianEulerExponentCompactBounds (source)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open MellinBridgePower (mellinPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonRadius (b : PTm n) := pointRadius (num 3*b) b (two*b) one

theorem fixed_radius (a b j : PTm n) (ha : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*b)) :
    Γ ⊢[PRAAx] le (pointRadius a b j one) (commonRadius b) := by
  unfold pointRadius commonRadius
  exact add_le_add_right (two*b) (add_le_add_right (b*one) (Common.add_le_add ha hj))

theorem point_ready (a b j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (lo : Γ ⊢[PRAAx] lt b a)
    (hi : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b)) :
    let z := mellinPoint a b j (b*one) b
    let D := b*b
    Γ ⊢[PRAAx] separated z D ⋏ separated (shifted z D) D ⋏
      source (shifted z D) (commonRadius b) D one ⋏
      source (shifted (shifted z D) D) (commonRadius b) D one := by
  intro z D
  ipra_rcases DecayGridPoint.point_ready a b j one hb lo as ⟨away,shiftAway,first,second⟩
  have grow := mul_le_mul_right D (fixed_radius a b j hi vert)
  exact .andI away (.andI shiftAway
    (.andI (.andI first.andE₁ (.andI first.andE₂.andE₁ (bounded_mono first.andE₂.andE₂ grow)))
      (.andI second.andE₁ (.andI second.andE₂.andE₁ (bounded_mono second.andE₂.andE₂ grow)))))

#print axioms point_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourFixedMellinPoint
