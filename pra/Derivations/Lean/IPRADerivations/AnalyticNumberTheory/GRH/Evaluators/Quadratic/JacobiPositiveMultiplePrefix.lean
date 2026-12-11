import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! Exact reindexing of a finite sum over positive multiples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiPositiveMultiplePrefix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (rB inst3_rB reindex)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def masked (f : PTm 2) : PTm 2 :=
  let i := var 0
  let e := fstT (var 1)
  let x := sndT (var 1)
  eqb (rem i e) zero*(sg i*inst2 f i x)

private def multiples (f : PTm 2) : PTm 2 :=
  let i := fstT (var 1)*var 0
  let x := sndT (var 1)
  sg i*inst2 f i x

/-- Positive input (i+1), kept exactly if (e) divides it. -/
def maskedPositive (f : PTm 2) : PTm 2 := shiftBody (masked f)

/-- The positive multiple (e(i+1)). -/
def positiveMultiples (f : PTm 2) : PTm 2 := shiftBody (multiples f)

private theorem masked_at (f : PTm 2) (e x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (masked f) i (pairT e x) ≐ eqb (rem i e) zero*(sg i*inst2 f i x) := by
  have coefficient := Common.congrEqb (congrAp2 remF (.eqRefl i) (fst_pair (Γ := Γ) e x)) (.eqRefl zero)
  have read := congrInst2 f (.eqRefl i) (snd_pair (Γ := Γ) e x)
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT e x] (masked f) ≐ _
  simpa only [masked, subst_inst2, subst_eqb, subst_ap2, subst_fstT, subst_sndT,
    sg, PTm.subst_monus, PTm.subst_succ, PTm.subst_mul, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using congrMul coefficient (congrMul (.eqRefl _) read)

private theorem multiples_at (f : PTm 2) (e x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiples f) i (pairT e x) ≐ sg (e*i)*inst2 f (e*i) x := by
  have multiple := congrMul (fst_pair (Γ := Γ) e x) (.eqRefl i)
  have read := congrInst2 f multiple (snd_pair (Γ := Γ) e x)
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT e x] (multiples f) ≐ _
  simpa only [multiples, subst_inst2, subst_fstT, subst_sndT, sg, PTm.subst_monus,
    PTm.subst_succ, PTm.subst_zero, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using congrMul (Common.congrSg multiple) read

theorem masked_positive_at (f : PTm 2) (e x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedPositive f) i (pairT e x) ≐
      eqb (rem (succ i) e) zero*inst2 f (succ i) x := by
  rw [maskedPositive, inst2_shiftBody]
  ipra_rw [masked_at, sg_succ, one_mul]

theorem positive_multiple_at (f : PTm 2) (e x i : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] inst2 (positiveMultiples f) i (pairT e x) ≐ inst2 f (e*succ i) x := by
  rw [positiveMultiples, inst2_shiftBody]
  ipra_rw [multiples_at, Common.sg_of_one_le (Common.one_le_mul e (succ i) he (Common.one_le_succ i)), one_mul]

private theorem same_row (f : PTm 2) (e x i : PTm n)
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    Γ ⊢[PRAAx] inst2 (masked f) i (pairT e x) ≐ inst3 (rB (multiples f)) i e (pairT e x) := by
  rw [inst3_rB]
  refine (masked_at f e x i).eqTrans
    (.eqTrans ?_ (congrMul (.eqRefl _) (multiples_at f e x (quo i e))).eqSymm)
  ipra_cases (eq_or_ne (rem i e) zero) as [hit, miss] with [he]
  · have read := eq_of_dvd' he hit
    exact congrMul (.eqRefl _) (congrMul (Common.congrSg read) (congrInst2 f read (.eqRefl x)))
  · ipra_rw* [eqb_of_ne miss, zero_mul]

/-- Reindex a positive prefix, keeping exactly `quo X e` multiples. -/
theorem multiple_prefix_sum (f : PTm 2) (X e x : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] ap2 (sumF (maskedPositive f)) X (pairT e x) ≐
      ap2 (sumF (positiveMultiples f)) (quo X e) (pairT e x) := by
  let p := pairT e x
  let K := quo X e
  let u := masked f
  let v := multiples f
  have hE := Common.pos_of_one_le he
  have initial : Γ ⊢[PRAAx] inst2 u zero p ≐ zero := by
    ipra_rw [masked_at, sg_zero, zero_mul, mul_zero]
  have shifted : Γ ⊢[PRAAx] ap2 (sumF u) (succ X) p ≐ ap2 (sumF (maskedPositive f)) X p := by
    ipra_rw [sum_shift u X p, initial, zero_add]
  have across : Γ ⊢[PRAAx] ap2 (sumF u) (succ X) p ≐ ap3 (sum2F (rB v)) (succ X) e p := by
    refine (sum2_eq_sum_ignore_parameter u (succ X) e p).eqSymm.eqTrans ?_
    refine sum2_congr_bounded _ _ _ _ _ _ _ ?_
    ipra_enter [inRange] with [hE] using [p]
    rw [inst3_ignore_parameter]
    exact same_row f (Syn.shift e) (Syn.shift x) (var 0) hE
  have d := div_mod_at (x := X) hE
  have endAt : Γ ⊢[PRAAx] quo (succ X+pred e) e ≐ succ K := by
    refine (div_mod_unique_at hE ?_ d.andE₂).andE₁
    ipra_lc natEq d.andE₁ - natEq hE
  have removeZero : Γ ⊢[PRAAx] inst2 v zero p ≐ zero := by
    ipra_rw [multiples_at, mul_zero, sg_zero, zero_mul]
  have last : Γ ⊢[PRAAx] ap2 (sumF v) (succ K) p ≐ ap2 (sumF (positiveMultiples f)) K p := by
    ipra_rw [sum_shift v K p, removeZero, zero_add]
  ipra_rw [← shifted, across, reindex v (K := succ X) (x := p) hE, endAt, last]

#print axioms multiple_prefix_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiPositiveMultiplePrefix
