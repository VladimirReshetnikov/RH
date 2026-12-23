import IPRADerivations.Core.WeightedFubini
import IPRADerivations.Foundations.SignedWeightedNatural
import IPRADerivations.Foundations.SignedWeightedSum

/-! # Weighted sums of rows extended by zero

Sum the natural entries of a matrix along each row and extend the
result by zero beyond its row count. A signed weighted sum up to any
larger cutoff equals the original sum in column order. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.SignedWeightedFubini

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold (weighted)
open LeanProofs.IPRA.Foundations.SignedWeightedNatural (natural_weight signed_nat_val)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open LeanProofs.IPRA.WeightedFubini (columnFirst row_sum exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body (f data : PTm 2) (N Q : PTm 1) : PTm 2 :=
  sg (monus (scalarAt N (var 1)) (var 0))*ap2 (sumF f) (scalarAt Q (var 1)) data

def row (f data : PTm 2) (N Q : PTm 1) := ZB.ofNat (body f data N Q)

private theorem body_at (f data : PTm 2) (N Q : PTm 1) (p x : PTm n) :
    inst2 (body f data N Q) p x = sg (monus (scalarAt N x) p)*
      ap2 (sumF f) (scalarAt Q x) (inst2 data p x) := by
  simp only [body,inst2,sg,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    subst_ap2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem body_before (f data : PTm 2) (N Q : PTm 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] lt p (scalarAt N x)) :
    Γ ⊢[PRAAx] inst2 (body f data N Q) p x ≐ ap2 (sumF f) (scalarAt Q x) (inst2 data p x) := by
  rw [body_at]
  exact (congrMul (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hp))
    (.eqRefl _)).eqTrans (one_mul _)

private theorem body_after (f data : PTm 2) (N Q : PTm 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] le (scalarAt N x) p) :
    Γ ⊢[PRAAx] inst2 (body f data N Q) p x ≐ zero := by
  rw [body_at]
  exact mul_eq_zero_of_left ((Common.congrSg hp).eqTrans sg_zero)

theorem row_at (f data : PTm 2) (N Q : PTm 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] lt p (scalarAt N x)) :
    Γ ⊢[PRAAx] ZT.eq ((row f data N Q).val p x)
      (ZT.ofNat (ap2 (sumF f) (scalarAt Q x) (inst2 data p x))) := by
  apply ZT.derive
  simp only [row,signed_nat_val,ZT.toZ_ofNat]
  exact natEq (body_before f data N Q p x hp)

theorem row_after (f data : PTm 2) (N Q : PTm 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] le (scalarAt N x) p) :
    Γ ⊢[PRAAx] ZT.eq ((row f data N Q).val p x) (ZT.ofNat zero) := by
  apply ZT.derive
  simp only [row,signed_nat_val,ZT.toZ_ofNat]
  exact natEq (body_after f data N Q p x hp)

theorem row_total (f data w : PTm 2) (N Q : PTm 1) (M x : PTm n)
    (inside : Γ ⊢[PRAAx] le (scalarAt N x) M) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (row f data N Q) w).sum M x)
      (ZT.ofNat (columnFirst f data w (scalarAt N x) (scalarAt Q x) x)) := by
  apply ZT.derive
  rw [row,natural_weight,ZT.toZ_ofNat]
  refine natEq ?_
  refine (sum_cut_at _ inside ?_).eqTrans
    ((sum_congr_bounded _ _ _ _ _ ?_).eqTrans (exchange f data w _ _ _))
  · ipra_enter using [subst_scalarAt]
    rw [inst2_mul]
    exact mul_eq_zero_of_left (body_after f data N Q _ (Syn.shift x) (le_add_right _ _))
  · ipra_enter [hp] using [subst_scalarAt,subst_pairT]
    rw [inst2_mul]
    exact (congrMul (body_before f data N Q _ (Syn.shift x) hp) (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans (row_sum f data w _ _ _).eqSymm)

#print axioms row_at
#print axioms row_after
#print axioms row_total

end LeanProofs.IPRA.Foundations.SignedWeightedFubini
