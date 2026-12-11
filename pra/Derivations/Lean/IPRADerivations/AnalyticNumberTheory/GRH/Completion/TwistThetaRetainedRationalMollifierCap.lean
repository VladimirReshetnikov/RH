import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTargetAddress

/-! Read the retained detector's stored mollifier bound at the exact
rational query used by the report. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRationalMollifierCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open TwistChoiceSelection (parameters)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedStoredRight (indexed_mollifier_cap storedPolynomials)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripTargetAddress (targetIndex target_address)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rational point has an exact address on the same stored mollifier
grid, so its original detector cap needs no additional precision. -/
theorem stored_mollifier_at_target (d Q o a g W s p₀ z Y A D : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (Q*W) g))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    let t := pw (Q*W) g
    let C := (Q*W)*(Q*W)+num 3
    Γ ⊢[PRAAx] bounded (evaluate (storedPolynomials d Q o s t z Y C).2 (node A B D)) C one := by
  intro t C
  let b := one*D
  let i := targetIndex Y one A D B
  have hb := positive_product one D (le_refl one) hD
  ipra_rcases target_address Y one A D B (le_refl one) hD hA hB as ⟨hi, point, _, _⟩
  have cap := indexed_mollifier_cap d Q o a g W s p₀ z Y b i hQ ho hW size large hb hi clock₀ off
  exact bound_congr (evaluate_congr (.eqRefl _) point) (.eqRefl _) (.eqRefl _) cap

#print axioms stored_mollifier_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRationalMollifierCap
