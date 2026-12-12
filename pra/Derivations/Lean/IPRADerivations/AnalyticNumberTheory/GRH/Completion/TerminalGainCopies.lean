import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainWeight
import IPRADerivations.Foundations.SignedSumScale

/-! Repeat each rounded gain by a common multiplicity, for instance
twice the selected rank. The local exponents and the aggregate gain
use the same multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCopies

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open RationalPrimeProductHeight (signedCap)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)
open TerminalGainTable (table initial)
open TerminalGainWeight (reads weight_eq)
open TerminalPlaceLog (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def copies (a : ZB) (c : PTm 1) := weighted a (scalarAt c (var 1))

private theorem constant_at (c : PTm 1) (i x : PTm n) :
    inst2 (scalarAt c (var 1)) i x = scalarAt c x := by
  simp only [inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem local_gain (a : ZB) (c : PTm 1) (N C i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] le N C) :
    Γ ⊢[PRAAx] ZT.eq (signedCap (table (copies a c) N C x) i)
      (-(ZT.ofNat (scalarAt c x)*a.val i x)) := by
  have r := initial (copies a c) N C i x hi h
  apply ZT.derive
  rw [ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val]
  unfold ZT.toZ
  rw [natEq r.andE₁,natEq r.andE₂]
  simp only [copies,weighted,inst2_mul,constant_at,Q.mk_mul,map_mul]
  ring

theorem repeated (a : ZB) (w : PTm 2) (c : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (copies a c) w).sum N x)
      (ZT.ofNat (scalarAt c x)*(weighted a w).sum N x) := by
  apply ZT.derive
  rw [ZT.toZ_mul]
  refine sum_scale _ _ N x x (ZT.ofNat (scalarAt c x)) ?_
  ipra_enter [_hi] using [subst_scalarAt]
  apply ZT.derive
  simp only [copies,weighted,ZB.toZ_val,inst2_mul,constant_at,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem price_gain (a : ZB) (w : PTm 2) (c : PTm 1) (N C x M L : PTm n)
    (h : Γ ⊢[PRAAx] le N C) (logs : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] ZT.eq (weight (table (copies a c) N C x) C M L)
      (-(ZT.ofNat (scalarAt c x)*(weighted a w).sum N x)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (weight_eq (copies a c) w N C x M L h logs),ZT.toZ_neg,ZT.toZ_neg,
    ZT.toZ_eq (repeated a w c N x)]

#print axioms local_gain
#print axioms price_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCopies
