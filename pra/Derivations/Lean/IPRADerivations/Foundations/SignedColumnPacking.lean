import IPRADerivations.Foundations.SignedWeightedColumns

/-! # Store an exact signed price in a two-argument column

The first variable is the row index. Pair the column index with
the original parameter, and read back with unit weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedWeightedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold (weighted)
open LeanProofs.IPRA.SumTactics (inst2_mul)

def pack (x : ZT 3) : ZB := (⟨x.pos,x.neg⟩ : ZB3).colBody

theorem weighted_one {n : ℕ} {Γ : List (Fm PTm n)} (A : ZB) (i z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted A one).val i z) (A.val i z) := by
  apply ZT.eq_of_parts
  · change Γ ⊢[PRAAx] inst2 (A.pos*one) i z ≐ _
    rw [inst2_mul,show inst2 one i z = one by simp [inst2,one]]
    exact (mul_comm _ _).eqTrans (one_mul _)
  · change Γ ⊢[PRAAx] inst2 (A.neg*one) i z ≐ _
    rw [inst2_mul,show inst2 one i z = one by simp [inst2,one]]
    exact (mul_comm _ _).eqTrans (one_mul _)

theorem packed_at {Γ : List (Fm PTm 3)} (x : ZT 3) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (pack x) one).val (var 0) (pairT (var 1) (var 2))) x := by
  have e (t : PTm 3) : inst3 t (var 0) (var 1) (var 2) = t := by
    unfold inst3
    rw [show (![var 0,var 1,var 2] : Fin 3 → PTm 3) = var by funext i; fin_cases i <;> rfl]
    exact Syn.subst_id t
  have h := ZB3.colBody_val (Γ := Γ) (⟨x.pos,x.neg⟩ : ZB3) (var 0) (var 1) (var 2)
  simp only [ZB3.val,e] at h
  apply ZT.derive
  exact (ZT.toZ_eq (weighted_one _ _ _)).trans (ZT.toZ_eq h)

#print axioms weighted_one
#print axioms packed_at

end LeanProofs.IPRA.Foundations.SignedWeightedColumns
