import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridPrice

/-! # The scalar price from a rounded center and a period sample

The powered modulus of the scalar has a rational period factor U/Y.
Cancel this factor against its harmonic logarithm bound. At mesh M ≥ r,
the center error and the harmonic roundings together cost at most four
of the 31 units reserved before the radial split. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_scale_cancel)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_cancel_power)
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_scalar_of_sample (E F G r M U Y V cp cn : PTm n) (c : ZT n) (T W : PTm n)
    (he : Γ ⊢[PRAAx] le one E) (hf : Γ ⊢[PRAAx] le one F)
    (hg : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] le one r)
    (mesh : Γ ⊢[PRAAx] le r M)
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*F)*c)
      (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn)+ZT.ofNat (F*G)))
    (price : Γ ⊢[PRAAx] under U Y (M*F)
      (ZT.ofNat M*(ZT.ofNat V-ZT.ofNat E*(ZT.ofNat (F+cp)-ZT.ofNat cn))+
        ZT.ofNat (F*(two*E+one))))
    (cap : Γ ⊢[PRAAx] under (pw T E*Y) (pw W E*U) G
      (ZT.ofNat E*(ZT.ofNat G+c))) :
    Γ ⊢[PRAAx] under T W (E*F) (ZT.ofNat (available V r E F)) := by
  have room : Γ ⊢[PRAAx] le (M*E*F + r*F*(two*E+one)) (num 31*M*E*r*ceilDiv F r) := by
    ipra_le 31*𝔞 (M*E)*sl (ceilDiv_mul F r hr) + 27*𝔞 (M*E*F) +
      3*𝔞 (E*F)*sl mesh + 𝔞 (r*F)*sl he
  refine under_cancel_power E he hg (Common.one_le_mul _ _ (le_trans hr mesh) hf)
    (Common.one_le_mul _ _ he hf) cap price ?_
  apply zle_scale_cancel hr
  unfold available
  ipra_zle 𝔞 (E*F)*(𝔞 (M*E)*zsl center + 𝔞 G*sl room)

#print axioms under_scalar_of_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
