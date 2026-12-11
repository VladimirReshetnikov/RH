import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompletedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedRationalMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReportVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedVertexSelection

/-! Apply the retained Mellin product at each original interior
vertex, then transfer its lower bound through the Euler correction. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedMellinVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RetainedPrimitivePacket (conductor selected_induces induces)
open TwistThetaOrdinaryReportRow (height_fits_strip)
open TwistThetaOrdinaryReportVertex (offsetNumerator ordinateNumerator targetDenominator)
open TwistThetaRetainedLeftPrefix (time_floor)
open TwistThetaRetainedRationalMollifierCap (stored_mollifier_at_target)
open TwistThetaRetainedReportTarget (target_of_unmarked)
open TwistThetaRetainedReportVertex (evaluator_at_vertex)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight)

/-- The analytic test passes at every retained interior report vertex. -/
theorem vertex : TwistThetaRetainedVertexSelection.Vertex := by
  intro n Γ d q o a k V s p z H J ks S i j hq ho hV hd odd class7 cop copPrimitive small hX hk
    scheduled height cap threshold bits clock₀ off stage hS left right gain hj hH
  let X := q*V
  let t := pw X k
  let Y := stripHeight X k H
  let A := offsetNumerator S i
  let D := targetDenominator S
  let B := ordinateNumerator S H j
  have hX₂ : Γ ⊢[PRAAx] le two X := le_trans (by ipra_le!) hX
  have hX₁ := le_trans Common.one_le_two hX₂
  have hk₁ : Γ ⊢[PRAAx] le one k := le_trans (by ipra_le!) hk
  have ht := time_floor q k V H hq hk₁ scheduled
  have large : Γ ⊢[PRAAx] le (num 48) t := le_trans (by ipra_le!) ht
  have wide := height_fits_strip X k H hX₁
  have scale : Γ ⊢[PRAAx] le (X*X*(X*X)*X) t :=
    le_congr (by ipra_pow_eq : Γ ⊢[PRAAx] pw X (num 5) ≐ X*X*(X*X)*X) (.eqRefl _)
      (pw_le_pw_exp hX₁ (le_trans (by ipra_le!) hk))
  have selected := selected_induces q o (Common.pos_of_one_le hq) ho
  unfold induces at selected
  have smallTwist : Γ ⊢[PRAAx] le (succ d) (pw X (two*k)) :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (succ d) selected.andE₁)) small
  ipra_rcases evaluator_at_vertex q o (succ d) J S H i j hq ho hd odd copPrimitive hS left right hj hH
    as ⟨_, hD, hA, hB, _⟩
  have mollifier := stored_mollifier_at_target d q o a k V s p z Y A D B hq ho hV hX₂ large clock₀ off
    hD hA (le_trans hB (mul_le_mul_right D wide))
  have residual := target_of_unmarked d q o a k V s p z H (commonHarmonicClock X k) Y A D B
    hq ho hV hX₂ hk₁ scheduled hd odd class7 copPrimitive small bits clock₀ off hD
    (le_refl _) (le_refl _) hA gain hB
  have product := TwistThetaRetainedCompletedProduct.completed_product_at_target d q o s X t z Y H A D B
    hq ho ht bits hX₂ scale cap hD wide hA hB
    mollifier residual
  exact (TwistThetaRetainedEulerTarget.passing q o (succ d) V k z Y J H S i j ks _ _
    hq hV ho hd odd cop hX hk height smallTwist threshold hS left right hj hH stage)
    product.andE₁ mollifier product.andE₂

#print axioms vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedMellinVertex
