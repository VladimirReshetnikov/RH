import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateObservations

/-! Multiply the positive chain bound by the class and projector factor,
then raise it to the selected rank. Compare that exact fraction with
the original observation ceiling at the refined denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr)
open RationalArithmetic (order_of_representations represents)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open TerminalGramProducer (ratio)
open TerminalHadamardScalar (rational_power_representation)
open TerminalRateBudget (scale raw scale_positive)
open TerminalRateCeiling (under top bottom paid fits)
open TerminalRateMargin (cap)
open TerminalRateProduct (product power change_scale)
open TerminalRestrictedGram (price)
open TerminalSourceProjectedCoordinates (projectionFactor)

variable {Γ : List (Fm PTm 1)}

def rate (r D X : PTm 1) (C : ZT 1) := ZT.ofNat r*(C+ZT.ofNat (D*X))

private theorem represented (W A B : PTm 1) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] represents (RationalConvexSecants.scale W (ratio A B)) (ZT.ofNat (W*A)) (one*B) := by
  have h := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat W) one (le_refl one))
    (normalize_preserves_value (ZT.ofNat A) B hB)
  apply scalar_congr (.eqRefl _) (h := h)
  · apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  · exact .eqRefl _

theorem selected (c G r A B D X u : PTm 1) (C : ZT 1)
    (hD : Γ ⊢[PRAAx] le one D)
    (chain : Γ ⊢[PRAAx] under A B D C)
    (projection : Γ ⊢[PRAAx] under (projectionFactor c G) one D (ZT.ofNat (D*X))) :
    Γ ⊢[PRAAx] price c G r (ratio A B) (cap (scale D u) (raw u (rate r D X C))) := by
  let W := projectionFactor c G
  let J := scale D u
  let a := rate r D X C
  let z := raw u a
  have hJ := scale_positive D u hD
  have access : Γ ⊢[PRAAx] under (W*A) (one*B) D (C+ZT.ofNat (D*X)) := by
    have order := product hD projection chain
    exact change_scale hD hD order (by
      apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat]
      ring)
  have capCost := power r hD access
  have refined : Γ ⊢[PRAAx] under (pw (W*A) r) (pw (one*B) r) J z :=
    change_scale hD hJ capCost (by
      apply ZT.derive
      simp only [J,z,a,rate,raw,scale,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,Q.mk_mul,map_mul]
      ring)
  have charge := fits _ _ J z hJ refined
  have den := (paid J z hJ).andE₁.andE₂
  have numerator := rational_power_representation _ _ _ r (represented W A B chain.andE₁.andE₂)
  refine order_of_representations _ _ _ _ _ _ numerator
    (normalize_preserves_value (ZT.ofNat (top J z)) (bottom J z) den) refined.andE₁.andE₂ den ?_
  ipra_zle sl charge

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedRate
