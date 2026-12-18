import IPRADerivations.Foundations.SignedWeightedRounding

/-! # The signed weighted sum of natural values -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedWeightedNatural

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_weight (f w : PTm 2) (N y : PTm n) :
    ZT.toZ Γ ((weighted (ZB.ofNat f) w).sum N y) =
      Groth.ι (Q.mk Γ (ap2 (sumF (f*w)) N y)) := by
  rw [← ZB.toZ_sum_ofNat]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  apply ZT.derive
  simp only [weighted,ZB.ofNat,ZB.toZ_val,inst2_mul,inst2_zero,Q.mk_mul,Q.mk_zero,map_mul,map_zero]
  ring

theorem signed_nat_val (f : PTm 2) (i y : PTm n) :
    (ZB.ofNat f).val i y = ZT.ofNat (inst2 f i y) := by
  simp only [ZB.ofNat,ZB.val,inst2_zero,ZT.ofNat]

#print axioms natural_weight

end LeanProofs.IPRA.Foundations.SignedWeightedNatural
