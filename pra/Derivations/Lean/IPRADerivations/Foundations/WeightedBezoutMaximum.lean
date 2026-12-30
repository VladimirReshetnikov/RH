import IPRADerivations.Foundations.WeightedBezoutRow
import IPRADerivations.Foundations.SignedFloorQuotient

/-! # Greatest attainable weighted integer total under a natural budget

A common price K is charged for each unit of the weighted total.
Every signed total is divisible by the gcd d of the weights, and
scaling a Bézout row by the quotient b/(K*d) attains the bound.
For an empty row or all zero weights this gives zero. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Foundations.WeightedBezout

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv gv_dvd)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_shift at_variable)
open TerminalGainCopies (copies repeated)
open TerminalDeterminantProduct (weighted_value)

variable (w : PTm 2) (N K b : PTm 1) {Γ : List (Fm PTm 1)}

def capacity := gv w N (var 0) * quo b (K * gv w N (var 0))

def best := copies (bezoutRow w N) (quo b (K * gv w N (var 0)))

theorem best_value :
    Γ ⊢[PRAAx] ZT.eq ((weighted (best w N K b) w).sum N (var 0))
      (ZT.ofNat (capacity w N K b)) := by
  apply ZT.derive
  rw [best,ZT.toZ_eq (repeated _ _ _ _ _),at_variable,ZT.toZ_mul,ZT.toZ_eq (bezout_value w N)]
  simp only [capacity,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem capacity_fits : Γ ⊢[PRAAx] le (K * capacity w N K b) b :=
  le_congr (mul_assoc K (gv w N (var 0)) _) (div_mod_eq b _).eqSymm (le_add_right _ _)

private def quotients (d : PTm 1) := quo w (scalarAt d (var 1))

private theorem quotients_at {n : ℕ} (d : PTm 1) (i x : PTm n) :
    inst2 (quotients w d) i x = quo (inst2 w i x) (scalarAt d x) := by
  simp only [quotients,inst2,quo,subst_ap2,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem factored_entry {n : ℕ} {Δ : List (Fm PTm n)} (A : ZB) (d : PTm 1) (i x : PTm n)
    (h : Δ ⊢[PRAAx] dvd (scalarAt d x) (inst2 w i x)) :
    Δ ⊢[PRAAx] ZT.eq ((weighted A w).val i x)
      (ZT.ofNat (scalarAt d x) * (weighted A (quotients w d)).val i x) := by
  apply ZT.derive
  rw [weighted_value,ZT.toZ_mul,ZT.toZ_mul,weighted_value,quotients_at]
  ipra_lc ZT.toZ Δ (A.val i x) * natEq (factor_of_dvd h)

private theorem weighted_multiple (A : ZB) :
    let d := gv w N (var 0)
    Γ ⊢[PRAAx] ZT.eq ((weighted A w).sum N (var 0))
      (ZT.ofNat d * (weighted A (quotients w d)).sum N (var 0)) := by
  intro d
  apply ZT.derive
  rw [ZT.toZ_mul]
  refine SignedSumScale.sum_scale _ _ _ _ _ _ ?_
  ipra_enter [hi] using [ZT.subst_ofNat]
  have read : Syn.shift d = gv w (Syn.shift N) (var 1 : PTm 2) := by
    simp only [d,gv,Syn.shift,subst_ap2,Syn.subst_var,Fin.succ_zero_eq_one]
  have h := gv_dvd w (N := Syn.shift N) (x := (var 1 : PTm 2)) hi
  rw [← read,← at_shift] at h
  have e := factored_entry w A d (var 0) (var 1 : PTm 2) h
  rw [at_shift] at e
  exact e

private theorem largest {n : ℕ} {Δ : List (Fm PTm n)} (d k t : PTm n) (T R : ZT n)
    (factor : Δ ⊢[PRAAx] ZT.eq T (ZT.ofNat d * R))
    (hk : Δ ⊢[PRAAx] le one k)
    (paid : Δ ⊢[PRAAx] zle (ZT.ofNat k * T) (ZT.ofNat t)) :
    Δ ⊢[PRAAx] zle T (ZT.ofNat (d * quo t (k * d))) := by
  ipra_cases (zero_or_succ d) as [hz,hp] with [factor,hk,paid]
  · ipra_zle 𝔞 (d * quo t (k * d)) with -ZT.toZ_eq factor - ZT.toZ _ R * natEq hz
  · have low : ((d ≐ succ (pred d)) :: Δ) ⊢[PRAAx] zle (ZT.ofNat (k*d) * R) (ZT.ofNat t) := by
      ipra_zle zsl paid with 𝔞 k * ZT.toZ_eq factor
    have m := SignedFloor.zle_quo_of_mul_le (Common.one_le_mul k d hk (Common.one_le_of_pos hp)) low
    ipra_zle 𝔞 d * zsl m with -ZT.toZ_eq factor

theorem optimal (A : ZB) (hk : Γ ⊢[PRAAx] le one K)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat K * (weighted A w).sum N (var 0)) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] zle ((weighted A w).sum N (var 0)) (ZT.ofNat (capacity w N K b)) :=
  largest (gv w N (var 0)) K b _ _ (weighted_multiple w N A) hk paid

#print axioms best_value
#print axioms capacity_fits
#print axioms optimal

end LeanProofs.IPRA.Foundations.WeightedBezout
