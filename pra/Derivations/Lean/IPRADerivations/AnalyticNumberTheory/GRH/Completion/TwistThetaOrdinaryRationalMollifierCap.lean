import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMollifierCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTargetAddress

/-! Evaluation of the literal stored mollifier at the original rational
target inherits the verified norm cap at its exact grid index. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRationalMollifierCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength)
open TwistChoiceSelection (parameters)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredMollifierCap (indexed_mollifier_cap)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime storedPolynomials)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripTargetAddress (targetIndex target_address)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stored_mollifier_at_target (d q a g W s p₀ z Y A D : PTm n) (B : ZT n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (size : Γ ⊢[PRAAx] le two (q*W)) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    Γ ⊢[PRAAx] bounded (evaluate (storedPolynomials d t z Y C).2 (node A B D)) C one := by
  intro t C
  let b := one*D
  let i := targetIndex Y one A D B
  let E := lowerTime t Y
  let T := upperTime t Y
  let k := frozenClockCap (binaryLength (accuracyDenominator t)) Y E T z
  have hb : Γ ⊢[PRAAx] le one b := positive_product one D (le_refl one) hD
  have hE : Γ ⊢[PRAAx] le one E :=
    le_trans Common.one_le_two (le_trans (le_add_right _ _) (le_add_right _ _))
  have hT : Γ ⊢[PRAAx] le two T := by ipra_le! using [T,upperTime]
  have hY : Γ ⊢[PRAAx] le (radius Y) (T+one) := le_trans (le_add_left _ _) (le_add_right _ _)
  ipra_rcases target_address Y one A D B (le_refl one) hD hA hB as ⟨hi,point,_,_⟩
  have cap := indexed_mollifier_cap d q a g W s p₀ z Y b i E T k hq hW size large hE hT hY
    hb hi clock₀ off
  exact bound_congr (evaluate_congr (.eqRefl _) point) (.eqRefl _) (.eqRefl _) cap

#print axioms stored_mollifier_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRationalMollifierCap
