import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCorrections

/-! # Maximum archimedean numerator at a fixed determinant price

Use the exact signed residual and period term on the same mesh. The
division is a single signed floor, even when the residual exceeds the
period credit.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open TerminalGainRounding (floor floor_bounds)

variable {Γ : List (Fm PTm 1)}

def archMaximum (E F D m c H a p P r v ℓ U : PTm 1) (W : ZT 1) :=
  let T := ZT.ofNat (m*c*H) - ZT.ofNat (E*a*c*p)
  ZT.ofNat (perCopy r v ℓ U) +
    floor (ZT.ofNat (D*P*r)*T - ZT.ofNat (E*D)*W) (E*P*F)

theorem original_net_iff_maximum (E F D m c H a p P r v ℓ U : PTm 1) (arch W : ZT 1)
    (hE : Γ ⊢[PRAAx] le one E) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] Fm.iff (originalNet E F D m c H a p P r v ℓ U arch W)
      (zle arch (archMaximum E F D m c H a p P r v ℓ U W)) := by
  let T := ZT.ofNat (m*c*H) - ZT.ofNat (E*a*c*p)
  let X := ZT.ofNat (D*P*r)*T - ZT.ofNat (E*D)*W
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hP) hF
  unfold originalNet archMaximum
  refine .andI ?_ ?_
  · ipra_enter [net] with [pos]
    have upper := le_floor (arch - ZT.ofNat (perCopy r v ℓ U)) X _ pos
      (by unfold X T; ipra_zle zsl net)
    unfold X T at upper
    ipra_zle zsl upper
  · ipra_enter [cap] with [pos]
    have lower := (floor_bounds X _ pos).andE₁
    unfold X T at lower
    ipra_zle 𝔞 (E*P*F)*zsl cap + zsl lower

#print axioms original_net_iff_maximum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
