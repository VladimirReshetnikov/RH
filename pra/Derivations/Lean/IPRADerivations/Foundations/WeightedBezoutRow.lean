import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.SignedWeightedSum
import IPRADerivations.Foundations.WeightedBezoutCoefficients

/-! # A signed row realizing the gcd of arbitrary natural weights

Run the coefficient program under a bounded sum. At each stage
the contribution of the old prefix is scaled uniformly, so the
sum invariant follows from the two-term Bézout identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.Foundations.WeightedBezout

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv gv_zero gv_succ)
open SignedBezout (u v g subst_u)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_shift)
open TerminalDeterminantProduct (weighted_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} (w : PTm 2)

private def terms : ZB3 :=
  let t := ZT.ofNat (inst2 w (var 1) (var 2 : PTm 3)) *
    coefficient w (var 0) (var 1) (var 2)
  ⟨t.pos,t.neg⟩

private theorem terms_at (N i x : PTm n) :
    ZT.toZ Γ ((terms w).rowBody.val i (pairT N x)) =
      ZT.toZ Γ (ZT.ofNat (inst2 w i x) * coefficient w N i x) := by
  rw [ZT.toZ_eq (ZB3.rowBody_val _ _ _ _)]
  change ZT.toZ Γ ((ZT.ofNat (inst2 w (var 1) (var 2 : PTm 3)) *
    coefficient w (var 0) (var 1) (var 2)).subst ![N,i,x]) = _
  simp only [ZT.subst_mul,ZT.subst_ofNat,subst_inst2,subst_coefficient,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

private theorem old_sum (N x : PTm n) :
    let t := (terms w).rowBody
    ZT.toZ Γ (t.sum N (pairT (succ N) x)) =
      ZT.toZ Γ (u (gv w N x) (ZT.ofNat (inst2 w N x))) * ZT.toZ Γ (t.sum N (pairT N x)) := by
  intro t
  refine SignedSumScale.sum_scale t t N _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_u,gv,subst_ap2,subst_inst2,ZT.subst_ofNat]
  apply ZT.derive
  unfold t
  rw [terms_at,ZT.toZ_mul,ZT.toZ_mul,terms_at,ZT.toZ_mul,ZT.toZ_eq (coefficient_old w _ hi),
    ZT.toZ_mul]
  ring

private theorem extend (N x : PTm n)
    (ih : Γ ⊢[PRAAx] ZT.eq ((terms w).rowBody.sum N (pairT N x)) (ZT.ofNat (gv w N x))) :
    Γ ⊢[PRAAx] ZT.eq ((terms w).rowBody.sum (succ N) (pairT (succ N) x))
      (ZT.ofNat (gv w (succ N) x)) := by
  have e := SignedBezout.combination (Γ := Γ) (gv w N x) (ZT.ofNat (inst2 w N x))
  have gg : Γ ⊢[PRAAx] gv w (succ N) x ≐ g (gv w N x) (ZT.ofNat (inst2 w N x)) :=
    (gv_succ w N x).eqTrans (Gcd.congrGcd (.eqRefl _) (IntOrder.zabs_ofNat _).eqSymm)
  apply ZT.derive
  rw [ZB.toZ_sum_succ,old_sum,ZT.toZ_eq ih,terms_at,ZT.toZ_mul,
    ZT.toZ_eq (coefficient_new w N x),ZT.toZ_ofNat (gv w (succ N) x),Q.sound gg,
    ← ZT.toZ_ofNat,← ZT.toZ_eq e]
  simp only [ZT.toZ_add,ZT.toZ_mul]
  ring

private theorem prefix_value (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((terms w).rowBody.sum N (pairT N x)) (ZT.ofNat (gv w N x)) := by
  ipra_induct N using [ZT.subst_eq,ZB.subst_sum,subst_pairT,ZT.subst_ofNat,gv,subst_ap2]
  · apply ZT.derive
    rw [ZB.toZ_sum_zero,ZT.toZ_ofNat,Q.sound (gv_zero w x),Q.mk_zero,map_zero]
  ipra_step [ih] using [ZT.subst_eq,ZB.subst_sum,subst_pairT,ZT.subst_ofNat,gv,subst_ap2]
  exact extend w _ _ ih

def bezoutRow (N : PTm 1) : ZB :=
  let t := coefficient w (scalarAt N (var 1 : PTm 2)) (var 0) (var 1)
  ⟨t.pos,t.neg⟩

theorem bezoutRow_at (N : PTm 1) (i x : PTm n) :
    (bezoutRow w N).val i x = coefficient w (scalarAt N x) i x := by
  change (coefficient w (scalarAt N (var 1 : PTm 2)) (var 0) (var 1)).subst ![i,x] = _
  simp only [subst_coefficient,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem bezout_value {Δ : List (Fm PTm 1)} (N : PTm 1) :
    Δ ⊢[PRAAx] ZT.eq ((weighted (bezoutRow w N) w).sum N (var 0))
      (ZT.ofNat (gv w N (var 0))) := by
  apply ZT.derive
  rw [← ZT.toZ_eq (prefix_value w N (var 0))]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] using [subst_pairT]
  apply ZT.derive
  rw [weighted_value,bezoutRow_at,terms_at]
  simp only [Syn.shift,at_shift]

#print axioms bezoutRow_at
#print axioms bezout_value

end LeanProofs.IPRA.Foundations.WeightedBezout
