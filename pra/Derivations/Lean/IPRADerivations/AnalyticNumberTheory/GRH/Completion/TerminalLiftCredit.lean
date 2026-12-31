import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGrants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPayload

/-! # Charge the initial column separately from the jets

The source estimate has denominator D. It contributes C to the
diagram numerator, once for the whole chain. Add the floor of J C / D
to the initial allowance at scale J. The old source term absorbs the
rounding loss. Neither the jet rates nor the branching rate change. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_scaled)
open TerminalGainRounding (floor floor_bounds)
open TerminalLiftDiagram (terms covered)
open TerminalLiftGrants (source restrict fits)
open TerminalLiftKernel.Program (allowance)
open TerminalLiftPayload (funds)
open TerminalLiftRateChoice (chosen response)
open TerminalLiftScaledRows (enough)
open TerminalRateBudget (scale scale_positive)

variable {Γ : List (Fm PTm 1)}

def initial (x J D C : PTm 1) :=
  source x J + floor (ZT.ofNat (J*C)) D

theorem input_bound {x J D C U V : PTm 1}
    (hx : Γ ⊢[PRAAx] le one x) (hj : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under U V D (ZT.ofNat C)) :
    Γ ⊢[PRAAx] under U V J (initial x J D C) := by
  have room := Common.one_le_mul _ _ hj (pw_one_le hx (num 68))
  have high := (floor_bounds (ZT.ofNat (J*C)) D hd).andE₂
  refine under_scaled hd hj cap ?_
  unfold initial source
  ipra_zle zsl high + 𝔞 D*sl room

private theorem remove_credit (x k J D y R C : PTm 1) (a z : ZT 1)
    (hj : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] ap2 (sumF terms) k y ≐ R)
    (h : Γ ⊢[PRAAx] covered k x J D (R+C) (source x J) a z) :
    Γ ⊢[PRAAx] funds k x J D y (initial x J D C) a z := by
  have low := (floor_bounds (ZT.ofNat (J*C)) D hd).andE₁
  refine .andI hj (.andI hd ?_)
  unfold covered enough at h
  unfold enough initial
  ipra_zle zsl h + zsl low with -𝔞 J*natEq hr

theorem funded (x k f F P E R debit H u y C : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 3) x) (hk : Γ ⊢[PRAAx] le (k*k) (num 4*x))
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one (E*F))
    (hr : Γ ⊢[PRAAx] ap2 (sumF terms) k y ≐ R) :
    let J := scale H u
    let z := chosen x k f F P E (R+C) debit H
    Γ ⊢[PRAAx] funds k x J (E*F) y (initial x J (E*F) C) (restrict x k f F P E debit J)
      (allowance H u (succ (succ (pw x (num 60)))) z) :=
  remove_credit x k _ _ y R C _ _ (scale_positive H u hh) hd hr
    (response x k f F P E (R+C) debit H u _ _ hd (fits x k f F P E debit H u hx hk hh hd))

#print axioms input_bound
#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
