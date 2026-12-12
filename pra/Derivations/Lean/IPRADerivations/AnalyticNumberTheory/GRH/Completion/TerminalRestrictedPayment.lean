import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexLogarithm

/-! The sole allowance for projection is a natural size test.
Generate the chain limit at the very same refined denominator as
the Gram ceiling, using one numerator unit for rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPayment

open_ipra
open EffectiveIndexLogarithm (log_le_of_le_two_pow)
open TerminalRateBudget (scale raw scale_positive)
open TerminalRateCeiling (under top bottom paid)
open TerminalRateMargin (cap)
open TerminalRateProduct (change_scale)
open TerminalRestrictedGram (price)
open TerminalRestrictedRate (selected rate)
open TerminalSourceProjectedCoordinates (projectionFactor)

variable {Γ : List (Fm PTm 1)}

def size (c G X : PTm 1) := le one G ⋏ le (projectionFactor c G) (pw two X)
def limit (D u : PTm 1) (C : ZT 1) := cap (scale D u) (raw u C-ZT.ofNat one)

theorem count (c G X D : PTm 1) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] size c G X) :
    Γ ⊢[PRAAx] under (projectionFactor c G) one D (ZT.ofNat (D*X)) := by
  have pos : Γ ⊢[PRAAx] le one (projectionFactor c G) := by
    ipra_pos [hc,h.andE₁] using [projectionFactor]
  have unit : Γ ⊢[PRAAx] under (projectionFactor c G) one one (ZT.ofNat X*ZT.ofNat one) :=
    .andI (.andI pos (le_refl one)) (log_le_of_le_two_pow _ X pos h.andE₂)
  exact change_scale (le_refl one) hD unit (by
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,Q.mk_one,map_mul,map_one]
    ring)

theorem priced (c G r D X u : PTm 1) (C : ZT 1)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] size c G X) :
    Γ ⊢[PRAAx] price c G r (limit D u C) (cap (scale D u) (raw u (rate r D X C))) := by
  let J := scale D u
  let z := raw u C-ZT.ofNat one
  have hJ := scale_positive D u hD
  have chain : Γ ⊢[PRAAx] under (top J z) (bottom J z) D C :=
    change_scale hJ hD (paid J z hJ) (by
      apply ZT.derive
      simp only [z,raw,scale,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
      ring)
  exact selected c G r _ _ D X u C hD chain (count c G X D hD hc h)

#print axioms count
#print axioms priced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPayment
