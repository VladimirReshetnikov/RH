import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.SignedWeightedRounding
import IPRADerivations.Foundations.SignedSumScale

/-! # Linear combinations of weighted signed sums

The multiplicity is evaluated at the parameter common to all rows.
Subtract the second signed sum after applying this multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open LeanProofs.IPRA.SumTactics (inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SignedGammaWindowSelection.Grid

/-- Evaluate a scalar body at the parameter common to all grid rows. -/
def scalarAt (t : PTm 1) (x : PTm n) := Syn.subst (fun _ => x) t

theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (t : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt t x) = scalarAt t (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

end SignedGammaWindowSelection.Grid

open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)

namespace TerminalGainPrice

theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by funext i; fin_cases i; rfl
  simp only [scalarAt,η,Syn.subst_id]

theorem at_shift (f : PTm 1) : scalarAt f (var 1 : PTm 2) = Syn.shift f := by
  have h := congrArg Syn.shift (at_variable f)
  simp only [Syn.shift,SignedGammaWindowSelection.Grid.subst_scalarAt,Syn.subst_var] at h
  exact h

end TerminalGainPrice

namespace TerminalDeterminantProduct

/-- Evaluate a signed row weighted by a natural body. -/
theorem weighted_value (R : ZB) (w : PTm 2) (p y : PTm n) :
    ZT.toZ Γ ((weighted R w).val p y) = ZT.toZ Γ (ZT.ofNat (inst2 w p y)*R.val p y) := by
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,weighted,ZB.toZ_val,inst2_mul,Q.mk_mul,map_mul]
  ring

#print axioms weighted_value

end TerminalDeterminantProduct

open TerminalDeterminantProduct (weighted_value)

namespace TerminalGainCopies

def copies (a : ZB) (c : PTm 1) := weighted a (scalarAt c (var 1))

theorem constant_at (c : PTm 1) (i x : PTm n) :
    inst2 (scalarAt c (var 1)) i x = scalarAt c x := by
  simp only [inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

/-- Read one entry after multiplying every row by the same scalar body. -/
theorem copies_at (a : ZB) (c : PTm 1) (p x : PTm n) :
    ZT.toZ Γ ((copies a c).val p x) =
      ZT.toZ Γ (ZT.ofNat (scalarAt c x)*a.val p x) := by
  rw [copies, weighted_value, constant_at]

theorem repeated (a : ZB) (w : PTm 2) (c : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (copies a c) w).sum N x)
      (ZT.ofNat (scalarAt c x)*(weighted a w).sum N x) := by
  apply ZT.derive
  rw [ZT.toZ_mul]
  refine sum_scale _ _ N x x (ZT.ofNat (scalarAt c x)) ?_
  ipra_enter [_hi] using [subst_scalarAt]
  apply ZT.derive
  simp only [weighted_value, copies_at, ZT.toZ_mul]
  ring

#print axioms copies_at
#print axioms repeated

end TerminalGainCopies

namespace TerminalCorrectedGain

open TerminalGainCopies (copies copies_at repeated)

private theorem difference_at (a b : ZB) (p x : PTm n) :
    ZT.toZ Γ ((a + -b).val p x) = ZT.toZ Γ (a.val p x) - ZT.toZ Γ (b.val p x) := by
  change ZT.toZ Γ ⟨inst2 (addBody a.pos b.neg) p x, inst2 (addBody a.neg b.pos) p x⟩ = _
  simp only [ZB.val, ZT.toZ, inst2_addBody, Q.mk_add, map_add]
  ring

def net (a E : ZB) (c : PTm 1) := copies a c + -E

theorem net_at (a E : ZB) (c : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((net a E c).val p x)
      (ZT.ofNat (scalarAt c x)*a.val p x-E.val p x) := by
  apply ZT.derive
  rw [net, difference_at, copies_at, ZT.toZ_sub]

theorem aggregate (a E : ZB) (c : PTm 1) (w : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (net a E c) w).sum N x)
      (ZT.ofNat (scalarAt c x)*(weighted a w).sum N x-(weighted E w).sum N x) := by
  let t := weighted (copies a c) w + -weighted E w
  apply ZT.derive
  rw [ZT.toZ_sub,← ZT.toZ_eq (repeated a w c N x)]
  suffices ZT.toZ Γ ((weighted (net a E c) w).sum N x) = ZT.toZ Γ (t.sum N x) by
    rw [this]
    unfold t
    rw [ZB.toZ_sum_add,ZB.toZ_sum_neg,sub_eq_add_neg]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  apply ZT.derive
  simp only [t, net, weighted_value, difference_at, ZT.toZ_mul]
  ring

#print axioms net_at
#print axioms aggregate

end TerminalCorrectedGain
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
