import IPRADerivations.Algebra.FiniteSeries.TowerModuleBasis
import IPRADerivations.Algebra.FiniteSeries.TowerAdicUniqueness
import IPRADerivations.Algebra.FiniteSeries.TowerParameterUnit
import IPRADerivations.Algebra.FiniteSeries.TowerUnitLift
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Multiplicative D-th Root Unit Adjustment and Ramified Quadratic Base in the Tower

Constructive ring-theoretic extensions for the tower packet
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − p U₀)` over `E = (ℤ/q)[w]/(f₀)` (`q = p^k`), closing the
arbitrary-unramified-unit tower requirements without any `GRH` dependencies:

1. **Section 1 — Constructive multiplicative Newton `D`-th root modulo nilpotent `(z)`**:
   For `rem (D · dInv) q = 1`, `z^K = 0`, and a unit `(c, cInv)` satisfying `1 - c = z · b₀`,
   the quadratic iteration `t ↦ t · (1 - dInv · (cInv · t^D - 1))` converges in `K` steps to
   a reduced unit `(t, tInv)` with `t^D = c` (`dth_root_of_nilpotent_shift`).
2. **Section 2 — Tower unit adjustment (`rh_field.tex`, `𝒜' ≅ E[X]/(X^D - p u_E(W))`)**:
   Given units `(U0, V0)` and `(U1, V1)` in `𝒜'` having the same residue in `k = (ℤ/p)[ȳ]/(f₀)`,
   builds `(t, tInv, Xtilde := t · X)` with `t · tInv = 1`, `tInv · Xtilde = X`, and
   `Xtilde^D = p • U1` (`tower_unit_adjust`), and applies this to an arbitrary unit `(u_E, v_E)`
   in `E` by seeding `U0` from relation-independent low evaluation (`tower_unit_adjust_at_root`).
3. **Section 3 — Ramified quadratic base over an arbitrary unramified unit**:
   For `D = I + I` and any unit `(b_π, c_π)` of `E` (`b_π · c_π = 1`) embedded at `W`, adjusts the
   tower parameter `X` so `Xtilde^D = p • (-C_emb²)` and obtains `P = -(B_emb · Xtilde^I)` with
   `P² = -p` and `B_emb · Xtilde^I = -P` (`tower_ramified_quadratic_unit`), plus a direct
   scalar-unit variant (`tower_ramified_quadratic_scalar`) needing no `p ∤ D` hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open MonicCoefficients (monic_unit_action monic_eval_self generator_power)

/-! ## Section 1: Multiplicative Newton D-th Root Modulo Nilpotent `(z)` -/

section MultiplicativeNewtonRoot

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
private theorem rb_power_unit [UnitalCoefficients] (q F R S m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffUnit q F R S) m ≐ coeffUnit q F R S := by
  ipra_induct m using [subst_coeffPower, subst_coeffUnit]
  · exact coeff_power_zero q F R S _
  · ipra_step [ih] with [hq, hF, hR] using [subst_coeffPower, subst_coeffUnit, pw]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    exact unit_square _ _ _ _ hq hF hR

omit [ModularCoefficients] in
private theorem rb_neg_congr (q F : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coeffNeg q F A ≐ coeffNeg q F B :=
  scalar_right_congr q F (pred q) h

omit [ModularCoefficients] in
private theorem rb_scale_neg (q F s A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F s (coeffNeg q F A) ≐ coeffNeg q F (coeffScale q F s A) := by
  unfold coeffNeg
  refine (scale_mul q F s (pred q) A hq).eqTrans ?_
  refine Prf.eqTrans ?_ (scale_mul q F (pred q) s A hq).eqSymm
  ipra_rw [mul_comm s (pred q)] using [subst_coeffScale]

omit [ModularCoefficients] in
private theorem rb_mul_neg_right (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffNeg q F B) ≐ coeffNeg q F (coeffMul q F R S A B) :=
  coeff_scalar_right q F R S (pred q) A B hq hF

omit [ModularCoefficients] in
private theorem rb_mul_neg_left (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffNeg q F A) B ≐ coeffNeg q F (coeffMul q F R S A B) :=
  coeff_scalar_left q F R S (pred q) A B hq

private theorem rb_mul_neg_neg (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffNeg q F A) (coeffNeg q F B) ≐ coeffMul q F R S A B :=
  (rb_mul_neg_left q F R S A (coeffNeg q F B) hq).eqTrans
    ((scalar_right_congr q F (pred q) (rb_mul_neg_right q F R S A B hq hF)).eqTrans
      (coeff_neg_neg_of_red q F (coeffMul q F R S A B) hq (one_product q F R S A B hq)))

omit [ModularCoefficients] in
private theorem rb_mul_sub_right (q F R S A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffSub q F B C) ≐
      coeffSub q F (coeffMul q F R S A B) (coeffMul q F R S A C) :=
  (mul_add_vec q F R S A B (coeffNeg q F C) hq).eqTrans
    (sum_congr q F (.eqRefl _) (rb_mul_neg_right q F R S A C hq hF))

private theorem rb_scale_one_of_rem (q F m A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] rem m q ≐ one) :
    Γ ⊢[PRAAx] coeffScale q F m A ≐ coeffScale q F one A :=
  (coeff_scale_rem q F m A hq).eqTrans (scale_scalar_congr q F A hm)

/-- Packed parameters `(q, F, R, S, D, dInv, cInv, z, a0)` for multiplicative Newton `D`-th root. -/
def dthRootData (q F R S D dInv cInv z a0 : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT D dInv) (pairT cInv z))) a0
omit [Coefficients] [ModularCoefficients] in
ipra_subst dthRootData

private def dthRootStart : PTm 1 :=
  let d := var 0
  let p1 := fstT (fstT d)
  let qF := fstT p1
  let rs := sndT p1
  let a0 := sndT d
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  pairT (coeffUnit q F R S) (pairT a0 (coeffUnit q F R S))

private def dthRootStep : PTm 3 :=
  let st := var 1
  let d := var 2
  let left := fstT d
  let p1 := fstT left
  let p2 := sndT left
  let qF := fstT p1
  let rs := sndT p1
  let Dd := fstT p2
  let cz := sndT p2
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  let D := fstT Dd; let dInv := sndT Dd
  let cInv := fstT cz; let z := sndT cz
  let t := fstT st
  let a := fstT (sndT st)
  let zp := sndT (sndT st)
  let zk := coeffMul q F R S z zp
  let e := coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D)) (coeffUnit q F R S)
  let h := coeffNeg q F (coeffScale q F dInv e)
  let tNext := coeffMul q F R S t (coeffAdd q F (coeffUnit q F R S) h)
  let Q := powerTaylorQuot q F R S (coeffUnit q F R S) h D
  let M := coeffMul q F R S (coeffAdd q F (coeffUnit q F R S) e) (coeffScale q F (dInv * dInv) Q)
  let aNext := coeffMul q F R S (coeffMul q F R S a a) (coeffSub q F M (coeffUnit q F R S))
  let zpNext := coeffMul q F R S zp zk
  pairT tNext (pairT aNext zpNext)

private def dthRootState (q F R S D dInv cInv z a0 s : PTm n) : PTm n :=
  ap2 (rec2 dthRootStart dthRootStep) s (dthRootData q F R S D dInv cInv z a0)
omit [Coefficients] [ModularCoefficients] in
ipra_subst dthRootState [subst_ap2, subst_dthRootData]

/-- Iterate `s` of the multiplicative Newton `D`-th root approximation `t_s`. -/
def dthRootT (q F R S D dInv cInv z a0 s : PTm n) : PTm n :=
  fstT (dthRootState q F R S D dInv cInv z a0 s)
omit [Coefficients] [ModularCoefficients] in
ipra_subst dthRootT [subst_dthRootState]

/-- Error cofactor `a_s` satisfying `cInv · t_s^D - 1 = (z · zp_s) · a_s`. -/
def dthRootA (q F R S D dInv cInv z a0 s : PTm n) : PTm n :=
  fstT (sndT (dthRootState q F R S D dInv cInv z a0 s))
omit [Coefficients] [ModularCoefficients] in
ipra_subst dthRootA [subst_dthRootState]

/-- Nilpotent power cofactor `zp_s` satisfying `z · zp_s = z^{2^s}`. -/
def dthRootZp (q F R S D dInv cInv z a0 s : PTm n) : PTm n :=
  sndT (sndT (dthRootState q F R S D dInv cInv z a0 s))
omit [Coefficients] [ModularCoefficients] in
ipra_subst dthRootZp [subst_dthRootState]

omit [ModularCoefficients] in
private theorem dthRootState_zero (q F R S D dInv cInv z a0 : PTm n) :
    Γ ⊢[PRAAx] dthRootState q F R S D dInv cInv z a0 zero ≐
      pairT (coeffUnit q F R S) (pairT a0 (coeffUnit q F R S)) := by
  refine (rec2_zero dthRootStart dthRootStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 dthRootStart (dthRootData q F R S D dInv cInv z a0) ≐ _
  ipra_eval [inst1, dthRootStart, dthRootData, subst_coeffUnit]

omit [ModularCoefficients] in
private theorem dthRootState_succ (q F R S D dInv cInv z a0 s : PTm n) :
    let t := dthRootT q F R S D dInv cInv z a0 s
    let a := dthRootA q F R S D dInv cInv z a0 s
    let zp := dthRootZp q F R S D dInv cInv z a0 s
    let zk := coeffMul q F R S z zp
    let e := coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D)) (coeffUnit q F R S)
    let h := coeffNeg q F (coeffScale q F dInv e)
    let tNext := coeffMul q F R S t (coeffAdd q F (coeffUnit q F R S) h)
    let Q := powerTaylorQuot q F R S (coeffUnit q F R S) h D
    let M := coeffMul q F R S (coeffAdd q F (coeffUnit q F R S) e) (coeffScale q F (dInv * dInv) Q)
    let aNext := coeffMul q F R S (coeffMul q F R S a a) (coeffSub q F M (coeffUnit q F R S))
    let zpNext := coeffMul q F R S zp zk
    Γ ⊢[PRAAx] dthRootState q F R S D dInv cInv z a0 (succ s) ≐
      pairT tNext (pairT aNext zpNext) := by
  refine (rec2_succ dthRootStart dthRootStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 dthRootStep s (dthRootState q F R S D dInv cInv z a0 s)
    (dthRootData q F R S D dInv cInv z a0) ≐ _
  dsimp only [dthRootT, dthRootA, dthRootZp]
  ipra_eval [dthRootStep, dthRootData, subst_coeffSub, subst_coeffMul, subst_coeffPower,
    subst_coeffUnit, subst_coeffNeg, subst_coeffScale, subst_coeffAdd, subst_powerTaylorQuot]

omit [ModularCoefficients] in
private theorem dthRootT_zero (q F R S D dInv cInv z a0 : PTm n) :
    Γ ⊢[PRAAx] dthRootT q F R S D dInv cInv z a0 zero ≐ coeffUnit q F R S :=
  (congrFst (dthRootState_zero q F R S D dInv cInv z a0)).eqTrans (fst_pair _ _)

omit [ModularCoefficients] in
private theorem dthRootA_zero (q F R S D dInv cInv z a0 : PTm n) :
    Γ ⊢[PRAAx] dthRootA q F R S D dInv cInv z a0 zero ≐ a0 :=
  (congrFst (congrSnd (dthRootState_zero q F R S D dInv cInv z a0))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

omit [ModularCoefficients] in
private theorem dthRootZp_zero (q F R S D dInv cInv z a0 : PTm n) :
    Γ ⊢[PRAAx] dthRootZp q F R S D dInv cInv z a0 zero ≐ coeffUnit q F R S :=
  (congrSnd (congrSnd (dthRootState_zero q F R S D dInv cInv z a0))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

omit [ModularCoefficients] in
private theorem dthRootT_succ (q F R S D dInv cInv z a0 s : PTm n) :
    let t := dthRootT q F R S D dInv cInv z a0 s
    let e := coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D)) (coeffUnit q F R S)
    let h := coeffNeg q F (coeffScale q F dInv e)
    Γ ⊢[PRAAx] dthRootT q F R S D dInv cInv z a0 (succ s) ≐
      coeffMul q F R S t (coeffAdd q F (coeffUnit q F R S) h) :=
  (congrFst (dthRootState_succ q F R S D dInv cInv z a0 s)).eqTrans (fst_pair _ _)

omit [ModularCoefficients] in
private theorem dthRootA_succ (q F R S D dInv cInv z a0 s : PTm n) :
    let t := dthRootT q F R S D dInv cInv z a0 s
    let a := dthRootA q F R S D dInv cInv z a0 s
    let e := coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D)) (coeffUnit q F R S)
    let h := coeffNeg q F (coeffScale q F dInv e)
    let Q := powerTaylorQuot q F R S (coeffUnit q F R S) h D
    let M := coeffMul q F R S (coeffAdd q F (coeffUnit q F R S) e) (coeffScale q F (dInv * dInv) Q)
    Γ ⊢[PRAAx] dthRootA q F R S D dInv cInv z a0 (succ s) ≐
      coeffMul q F R S (coeffMul q F R S a a) (coeffSub q F M (coeffUnit q F R S)) :=
  (congrFst (congrSnd (dthRootState_succ q F R S D dInv cInv z a0 s))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

omit [ModularCoefficients] in
private theorem dthRootZp_succ (q F R S D dInv cInv z a0 s : PTm n) :
    let zp := dthRootZp q F R S D dInv cInv z a0 s
    Γ ⊢[PRAAx] dthRootZp q F R S D dInv cInv z a0 (succ s) ≐
      coeffMul q F R S zp (coeffMul q F R S z zp) :=
  (congrSnd (congrSnd (dthRootState_succ q F R S D dInv cInv z a0 s))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

private theorem dth_root_step_quadratic [UnitalCoefficients]
    (q F R S D dInv cInv t zk a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hDd : Γ ⊢[PRAAx] rem (D * dInv) q ≐ one)
    (he : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D)) (coeffUnit q F R S) ≐
      coeffMul q F R S zk a) :
    let mul := coeffMul q F R S
    let one_c := coeffUnit q F R S
    let e := coeffSub q F (mul cInv (coeffPower q F R S t D)) one_c
    let h := coeffNeg q F (coeffScale q F dInv e)
    let tNext := mul t (coeffAdd q F one_c h)
    let Q := powerTaylorQuot q F R S one_c h D
    let M := mul (coeffAdd q F one_c e) (coeffScale q F (dInv * dInv) Q)
    let aNext := mul (mul a a) (coeffSub q F M one_c)
    let eNext := coeffSub q F (mul cInv (coeffPower q F R S tNext D)) one_c
    Γ ⊢[PRAAx] eNext ≐ mul (mul zk zk) aNext := by
  intro mul one_c e h tNext Q M aNext eNext
  have pos := le_trans Common.one_le_two hq
  have hu : Γ ⊢[PRAAx] coeffScale q F one one_c ≐ one_c := coeff_unit_one q F R S hq hF hR
  have he_red : Γ ⊢[PRAAx] coeffScale q F one e ≐ e :=
    coeff_sub_red q F (mul cInv (coeffPower q F R S t D)) one_c pos (one_product q F R S _ _ pos)
  have hh_red : Γ ⊢[PRAAx] coeffScale q F one h ≐ h := coeff_neg_red q F _ pos
  have h1pe : Γ ⊢[PRAAx] coeffAdd q F one_c e ≐ mul cInv (coeffPower q F R S t D) :=
    (add_comm_vec q F one_c e).eqTrans
      (coeff_sub_add_cancel_of_red q F (mul cInv (coeffPower q F R S t D)) one_c pos
        (one_product q F R S _ _ pos) hu)
  have hlin : Γ ⊢[PRAAx] mul (coeffScale q F D (coeffPower q F R S one_c (pred D))) h ≐
      coeffNeg q F e := by
    have hpow := rb_power_unit q F R S (pred D) hq hF hR
    have h1h := coeff_unit_mul_of_red q F R S h hq hF hR hh_red
    have hDh : Γ ⊢[PRAAx] mul (coeffScale q F D (coeffPower q F R S one_c (pred D))) h ≐
        coeffScale q F D h :=
      (mul_pair_congr q F R S (scalar_right_congr q F D hpow) (.eqRefl h)).eqTrans
        ((coeff_scalar_left q F R S D one_c h pos).eqTrans (scalar_right_congr q F D h1h))
    have hneg : Γ ⊢[PRAAx] coeffScale q F D h ≐ coeffNeg q F e :=
      (rb_scale_neg q F D (coeffScale q F dInv e) pos).eqTrans
        ((rb_neg_congr q F ((scale_mul q F D dInv e pos).eqTrans
          (rb_scale_one_of_rem q F (D * dInv) e pos hDd))).eqTrans
          (rb_neg_congr q F he_red))
    exact hDh.eqTrans hneg
  have htay : Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F one_c h) D ≐
      coeffAdd q F (coeffSub q F one_c e) (mul (mul h h) Q) := by
    have base := coeff_power_taylor q F R S one_c h D hq hF hR
    exact base.eqTrans (sum_congr q F (sum_congr q F (rb_power_unit q F R S D hq hF hR) hlin) (.eqRefl _))
  have hprod_t : Γ ⊢[PRAAx] mul cInv (coeffPower q F R S tNext D) ≐
      mul (coeffAdd q F one_c e) (coeffPower q F R S (coeffAdd q F one_c h) D) :=
    (mul_pair_congr q F R S (.eqRefl cInv)
      (coeff_power_product q F R S t (coeffAdd q F one_c h) D hq hF hR)).eqTrans
      ((coeff_mul_assoc q F R S cInv (coeffPower q F R S t D) _ hq hF hR).eqSymm.eqTrans
        (mul_pair_congr q F R S h1pe.eqSymm (.eqRefl _)))
  have hcross1 : Γ ⊢[PRAAx] mul (coeffAdd q F one_c e) (coeffSub q F one_c e) ≐
      coeffSub q F one_c (mul e e) := by
    have h_a := add_mul_vec q F R S one_c e (coeffSub q F one_c e) pos
    have h1x := coeff_unit_mul_of_red q F R S (coeffSub q F one_c e) hq hF hR
      (coeff_sub_red q F one_c e pos hu)
    have hex := (mul_add_vec q F R S e one_c (coeffNeg q F e) pos).eqTrans
      (sum_congr q F (coeff_mul_unit_of_red q F R S e hq hF hR he_red)
        (rb_mul_neg_right q F R S e e pos hF))
    have hstep := h_a.eqTrans (sum_congr q F h1x hex)
    have hre1 : Γ ⊢[PRAAx] coeffAdd q F (coeffSub q F one_c e) (coeffSub q F e (mul e e)) ≐
        coeffAdd q F (coeffAdd q F (coeffSub q F one_c e) e) (coeffNeg q F (mul e e)) :=
      (add_assoc_vec q F (coeffSub q F one_c e) e (coeffNeg q F (mul e e)) pos).eqSymm
    have hcancel : Γ ⊢[PRAAx] coeffAdd q F (coeffSub q F one_c e) e ≐ one_c :=
      coeff_sub_add_cancel_of_red q F one_c e pos hu he_red
    exact hstep.eqTrans (hre1.eqTrans (sum_congr q F hcancel (.eqRefl _)))
  have hhh : Γ ⊢[PRAAx] mul h h ≐ coeffScale q F (dInv * dInv) (mul e e) := by
    have h1 := rb_mul_neg_neg q F R S (coeffScale q F dInv e) (coeffScale q F dInv e) pos hF
    have h2 : Γ ⊢[PRAAx] mul (coeffScale q F dInv e) (coeffScale q F dInv e) ≐
        coeffScale q F (dInv * dInv) (mul e e) :=
      (coeff_scalar_left q F R S dInv e _ pos).eqTrans
        ((scalar_right_congr q F dInv (coeff_scalar_right q F R S dInv e e pos hF)).eqTrans
          (scale_mul q F dInv dInv (mul e e) pos))
    exact h1.eqTrans h2
  have hcross2 : Γ ⊢[PRAAx] mul (coeffAdd q F one_c e) (mul (mul h h) Q) ≐ mul (mul e e) M := by
    have hhhQ : Γ ⊢[PRAAx] mul (mul h h) Q ≐ mul (mul e e) (coeffScale q F (dInv * dInv) Q) :=
      (mul_pair_congr q F R S hhh (.eqRefl Q)).eqTrans
        ((coeff_scalar_left q F R S (dInv * dInv) (mul e e) Q pos).eqTrans
          (coeff_scalar_right q F R S (dInv * dInv) (mul e e) Q pos hF).eqSymm)
    exact (mul_pair_congr q F R S (.eqRefl _) hhhQ).eqTrans
      (coeff_mul_assoc_swap12 q F R S (coeffAdd q F one_c e) (mul e e)
        (coeffScale q F (dInv * dInv) Q) hq hF hR)
  have hprod_expand : Γ ⊢[PRAAx] mul cInv (coeffPower q F R S tNext D) ≐
      coeffAdd q F one_c (mul (mul e e) (coeffSub q F M one_c)) := by
    have hm1 := (mul_pair_congr q F R S (.eqRefl _) htay).eqTrans
      (mul_add_vec q F R S (coeffAdd q F one_c e) (coeffSub q F one_c e) (mul (mul h h) Q) pos)
    have hsum := hm1.eqTrans (sum_congr q F hcross1 hcross2)
    have hre2 := add_assoc_vec q F one_c (coeffNeg q F (mul e e)) (mul (mul e e) M) pos
    have hfac : Γ ⊢[PRAAx] coeffAdd q F (coeffNeg q F (mul e e)) (mul (mul e e) M) ≐
        mul (mul e e) (coeffSub q F M one_c) := by
      have hsub := rb_mul_sub_right q F R S (mul e e) M one_c pos hF
      have hunit := coeff_mul_unit_of_red q F R S (mul e e) hq hF hR (one_product q F R S e e pos)
      exact (add_comm_vec q F (coeffNeg q F (mul e e)) (mul (mul e e) M)).eqTrans
        ((sum_congr q F (.eqRefl _) (rb_neg_congr q F hunit.eqSymm)).eqTrans hsub.eqSymm)
    exact hprod_t.eqTrans (hsum.eqTrans (hre2.eqTrans (sum_congr q F (.eqRefl one_c) hfac)))
  have heNext : Γ ⊢[PRAAx] eNext ≐ mul (mul e e) (coeffSub q F M one_c) := by
    have hred_rem : Γ ⊢[PRAAx] coeffScale q F one (mul (mul e e) (coeffSub q F M one_c)) ≐
        mul (mul e e) (coeffSub q F M one_c) := one_product q F R S _ _ pos
    exact (coeffSub_congr q F (hprod_expand.eqTrans (add_comm_vec q F one_c _)) (.eqRefl one_c)).eqTrans
      (coeff_add_sub_cancel_of_red q F (mul (mul e e) (coeffSub q F M one_c)) one_c pos hred_rem hu)
  have hee : Γ ⊢[PRAAx] mul e e ≐ mul (mul zk zk) (mul a a) :=
    (mul_pair_congr q F R S he he).eqTrans (coeff_mul_pair_swap q F R S zk a zk a hq hF hR)
  exact heNext.eqTrans ((mul_pair_congr q F R S hee (.eqRefl _)).eqTrans
    (coeff_mul_assoc q F R S (mul zk zk) (mul a a) (coeffSub q F M one_c) hq hF hR))

private def dthRootInvFm (q F R S D dInv cInv z a0 s : PTm n) : Fm PTm n :=
  let t := dthRootT q F R S D dInv cInv z a0 s
  let a := dthRootA q F R S D dInv cInv z a0 s
  let zp := dthRootZp q F R S D dInv cInv z a0 s
  let zk := coeffMul q F R S z zp
  let e := coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D)) (coeffUnit q F R S)
  (e ≐ coeffMul q F R S zk a) ⋏ (zk ≐ coeffPower q F R S z (pw two s))

omit [ModularCoefficients] in
private theorem subst_dthRootInvFm {m : ℕ} (σ : Fin n → PTm m) (q F R S D dInv cInv z a0 s : PTm n) :
    Fm.subst (dthRootInvFm q F R S D dInv cInv z a0 s) σ =
      dthRootInvFm (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ D) (Syn.subst σ dInv) (Syn.subst σ cInv) (Syn.subst σ z)
        (Syn.subst σ a0) (Syn.subst σ s) := by
  simp only [dthRootInvFm, Fm.subst_and, Fm.subst_eq, subst_coeffSub, subst_coeffMul,
    subst_coeffPower, subst_coeffUnit, subst_dthRootT, subst_dthRootA, subst_dthRootZp,
    pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

omit [ModularCoefficients] in
private theorem dthRootInvFm_QF (q F R S D dInv cInv z a0 s : PTm n) :
    (dthRootInvFm q F R S D dInv cInv z a0 s).QF := by
  simp [dthRootInvFm, Fm.QF]

private theorem dth_root_invariant [UnitalCoefficients]
    (q F R S D dInv cInv z a0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hDd : Γ ⊢[PRAAx] rem (D * dInv) q ≐ one)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (h0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S cInv (coeffUnit q F R S)) (coeffUnit q F R S) ≐
      coeffMul q F R S z a0) :
    Γ ⊢[PRAAx] dthRootInvFm q F R S D dInv cInv z a0 s := by
  ipra_induct s using [subst_dthRootInvFm, dthRootInvFm_QF]
  · have ht0 := dthRootT_zero (Γ := Γ) q F R S D dInv cInv z a0
    have ha0 := dthRootA_zero (Γ := Γ) q F R S D dInv cInv z a0
    have hzp0 := dthRootZp_zero (Γ := Γ) q F R S D dInv cInv z a0
    have hzk0 : Γ ⊢[PRAAx] coeffMul q F R S z (dthRootZp q F R S D dInv cInv z a0 zero) ≐ z :=
      (mul_pair_congr q F R S (.eqRefl z) hzp0).eqTrans (coeff_mul_unit_of_red q F R S z hq hF hR hz)
    have hpow0 : Γ ⊢[PRAAx] coeffPower q F R S z (pw two zero) ≐ z :=
      (coeff_power_congr q F R S (.eqRefl z) (pw_zero two)).eqTrans
        (coeff_power_one_of_red q F R S z hq hF hR hz)
    have htpow0 : Γ ⊢[PRAAx]
        coeffPower q F R S (dthRootT q F R S D dInv cInv z a0 zero) D ≐ coeffUnit q F R S :=
      (coeff_power_congr q F R S ht0 (.eqRefl D)).eqTrans (rb_power_unit q F R S D hq hF hR)
    refine .andI ?_ (hzk0.eqTrans hpow0.eqSymm)
    exact (coeffSub_congr q F (mul_pair_congr q F R S (.eqRefl cInv) htpow0) (.eqRefl _)).eqTrans
      (h0.eqTrans (mul_pair_congr q F R S hzk0.eqSymm ha0.eqSymm))
  · ipra_step [ih] with [hq, hF, hR, hDd] using [subst_dthRootInvFm]
    ipra_scope k sh Δ shifting [q, F, R, S, D, dInv, cInv, z, a0]
    unfold dthRootInvFm at ih
    have hek := ih.andE₁
    have hzkp := ih.andE₂
    let t := dthRootT q' F' R' S' D' dInv' cInv' z' a0' k
    let a := dthRootA q' F' R' S' D' dInv' cInv' z' a0' k
    let zp := dthRootZp q' F' R' S' D' dInv' cInv' z' a0' k
    let mul := coeffMul q' F' R' S'
    let zk := mul z' zp
    let zk1 := mul z' (dthRootZp q' F' R' S' D' dInv' cInv' z' a0' (succ k))
    have ht_succ := dthRootT_succ (Γ := Δ) q' F' R' S' D' dInv' cInv' z' a0' k
    have ha_succ := dthRootA_succ (Γ := Δ) q' F' R' S' D' dInv' cInv' z' a0' k
    have hzp_succ := dthRootZp_succ (Γ := Δ) q' F' R' S' D' dInv' cInv' z' a0' k
    have hstep := dth_root_step_quadratic (Γ := Δ) q' F' R' S' D' dInv' cInv' t zk a hq hF hR hDd hek
    have hzk_sq : Δ ⊢[PRAAx] mul zk zk ≐ zk1 :=
      (coeff_mul_assoc q' F' R' S' z' zp zk hq hF hR).eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hzp_succ.eqSymm)
    have hpow2 : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two (succ k) :=
      (by ipra_ring : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two k * two).eqTrans (pw_succ two k).eqSymm
    have hzk1_pow : Δ ⊢[PRAAx] zk1 ≐ coeffPower q' F' R' S' z' (pw two (succ k)) :=
      hzk_sq.eqSymm.eqTrans ((mul_pair_congr q' F' R' S' hzkp hzkp).eqTrans
        ((coeff_power_add q' F' R' S' z' (pw two k) (pw two k) hq hF hR).eqSymm.eqTrans
          (coeff_power_congr q' F' R' S' (.eqRefl z') hpow2)))
    refine .andI ?_ hzk1_pow
    have ht_pow := coeff_power_congr q' F' R' S' ht_succ (.eqRefl D')
    have hcongr_e := coeffSub_congr q' F' (mul_pair_congr q' F' R' S' (.eqRefl cInv') ht_pow)
      (.eqRefl (coeffUnit q' F' R' S'))
    exact hcongr_e.eqTrans (hstep.eqTrans (mul_pair_congr q' F' R' S' hzk_sq ha_succ.eqSymm))

omit [ModularCoefficients] in
theorem dthRootT_reduced (q F R S D dInv cInv z a0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (dthRootT q F R S D dInv cInv z a0 s) ≐
      dthRootT q F R S D dInv cInv z a0 s := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_dthRootT, subst_coeffScale]
  · exact (scalar_right_congr q F one (dthRootT_zero q F R S D dInv cInv z a0)).eqTrans
      ((coeff_unit_one q F R S hq hF hR).eqTrans (dthRootT_zero q F R S D dInv cInv z a0).eqSymm)
  · ipra_step [_ih] with [pos] using [subst_dthRootT, subst_coeffScale]
    ipra_scope k sh Δ shifting [q, F, R, S, D, dInv, cInv, z, a0]
    have hts := dthRootT_succ (Γ := Δ) q' F' R' S' D' dInv' cInv' z' a0' k
    exact (scalar_right_congr q' F' one hts).eqTrans ((one_product q' F' R' S' _ _ pos).eqTrans hts.eqSymm)

/-- Constructive multiplicative Newton `D`-th root modulo nilpotent `(z)` (`z^K = 0`):
given `rem (D · dInv) q = 1`, `c · cInv = 1`, and `1 - c = z · b₀`, returns `t := dthRootT ... K`
and `tInv := t^(pred D) · cInv`, both reduced, with `t · tInv = 1` and `t^D = c`. -/
theorem dth_root_of_nilpotent_shift [UnitalCoefficients] (q F R S D dInv c cInv z K b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hDd : Γ ⊢[PRAAx] rem (D * dInv) q ≐ one)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hc_red : Γ ⊢[PRAAx] coeffScale q F one c ≐ c)
    (hcinv : Γ ⊢[PRAAx] coeffMul q F R S c cInv ≐ coeffUnit q F R S)
    (hshift : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) c ≐ coeffMul q F R S z b0) :
    let a0 := coeffMul q F R S cInv b0
    let t := dthRootT q F R S D dInv cInv z a0 K
    let tInv := coeffMul q F R S (coeffPower q F R S t (pred D)) cInv
    Γ ⊢[PRAAx] coeffScale q F one t ≐ t ⋏
      coeffScale q F one tInv ≐ tInv ⋏
      coeffMul q F R S t tInv ≐ coeffUnit q F R S ⋏
      coeffPower q F R S t D ≐ c := by
  intro a0 t tInv
  have pos := le_trans Common.one_le_two hq
  have hu : Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S :=
    coeff_unit_one q F R S hq hF hR
  have hcInv_c : Γ ⊢[PRAAx] coeffMul q F R S cInv c ≐ coeffUnit q F R S :=
    (coeff_mul_comm q F R S cInv c pos hF).eqTrans hcinv
  have h0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S cInv (coeffUnit q F R S)) (coeffUnit q F R S) ≐
      coeffMul q F R S z a0 := by
    have hL := coeffSub_congr q F (.eqRefl (coeffMul q F R S cInv (coeffUnit q F R S))) hcInv_c.eqSymm
    have hmul_sub := rb_mul_sub_right q F R S cInv (coeffUnit q F R S) c pos hF
    have hswap := coeff_mul_assoc_swap12 q F R S cInv z b0 hq hF hR
    exact hL.eqTrans (hmul_sub.eqSymm.eqTrans
      ((mul_pair_congr q F R S (.eqRefl cInv) hshift).eqTrans hswap))
  have hinv := dth_root_invariant q F R S D dInv cInv z a0 K hq hF hR hDd hz h0
  have hzk0 : Γ ⊢[PRAAx] coeffMul q F R S z (dthRootZp q F R S D dInv cInv z a0 K) ≐ coeffZero q F :=
    hinv.andE₂.eqTrans (coeff_power_zero_of_le q F R S z K (pw two K) hq hF hR hzK (le_pw_two K))
  have heK0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S cInv (coeffPower q F R S t D))
      (coeffUnit q F R S) ≐ coeffZero q F :=
    hinv.andE₁.eqTrans ((mul_pair_congr q F R S hzk0 (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hcInv_tD : Γ ⊢[PRAAx] coeffMul q F R S cInv (coeffPower q F R S t D) ≐ coeffUnit q F R S :=
    coeff_eq_of_sub_zero_of_red q F _ _ pos (one_product q F R S _ _ pos) hu heK0
  have ht_red := dthRootT_reduced (Γ := Γ) q F R S D dInv cInv z a0 K hq hF hR
  have htInv_red : Γ ⊢[PRAAx] coeffScale q F one tInv ≐ tInv := one_product q F R S _ _ pos
  have ht_tInv : Γ ⊢[PRAAx] coeffMul q F R S t tInv ≐ coeffUnit q F R S := by
    have hD_succ : Γ ⊢[PRAAx] succ (pred D) ≐ D := (Common.pos_of_one_le hD).eqSymm
    have htD_split : Γ ⊢[PRAAx] coeffMul q F R S t (coeffPower q F R S t (pred D)) ≐
        coeffPower q F R S t D :=
      (coeff_mul_comm q F R S t (coeffPower q F R S t (pred D)) pos hF).eqTrans
        ((coeff_power_succ q F R S t (pred D)).eqSymm.eqTrans
          (coeff_power_congr q F R S (.eqRefl t) hD_succ))
    exact (coeff_mul_assoc q F R S t (coeffPower q F R S t (pred D)) cInv hq hF hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S htD_split (.eqRefl cInv)).eqTrans
        ((coeff_mul_comm q F R S (coeffPower q F R S t D) cInv pos hF).eqTrans hcInv_tD))
  have htD_red : Γ ⊢[PRAAx] coeffScale q F one (coeffPower q F R S t D) ≐ coeffPower q F R S t D := by
    have hs := (coeff_power_congr q F R S (.eqRefl t) (Common.pos_of_one_le hD)).eqTrans
      (coeff_power_succ q F R S t (pred D))
    exact (scalar_right_congr q F one hs).eqTrans ((one_product q F R S _ _ pos).eqTrans hs.eqSymm)
  have htD_eq_c : Γ ⊢[PRAAx] coeffPower q F R S t D ≐ c :=
    (coeff_unit_mul_of_red q F R S (coeffPower q F R S t D) hq hF hR htD_red).eqSymm.eqTrans
      ((mul_pair_congr q F R S hcinv.eqSymm (.eqRefl _)).eqTrans
        ((coeff_mul_assoc q F R S c cInv (coeffPower q F R S t D) hq hF hR).eqTrans
          ((mul_pair_congr q F R S (.eqRefl c) hcInv_tD).eqTrans
            (coeff_mul_unit_of_red q F R S c hq hF hR hc_red))))
  exact .andI ht_red (.andI htInv_red (.andI ht_tInv htD_eq_c))

end MultiplicativeNewtonRoot

/-! ## Section 2: Tower Unit Adjustment -/

section TowerUnitAdjustment

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Residue in `k` of the Hensel root `W` equals `y = basis p a one`, for any unit `(U0, V0)` in `𝒜'`. -/
theorem tower_root_residue_of_unit (p k F N A D E a S T U0 V0 S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W x ≐ basis p a one := by
  intro q R u0 W r x
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have ha1 := le_trans Common.one_le_two ha
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have hom := data.andE₁
  have gen := data.andE₂.andE₁
  have nil1 := data.andE₂.andE₂
  have hroot := tower_root_unit p k F N A D E a S T U0 V0 S₂ s
    hp hk hF hFD size ha hIE haN hA1 high inv sepk
  let X := packedEval q F R S (basis q F one) (succ a) A
  let b0 := towerCofactor p q F R S S₂ N A a one E a V0
    (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S (basis q F one) (succ a) A) u0))
  let C := newtonWitC q F R S (succ a) A X (basis q F one) u0 (coeffUnit q F R S) b0 (D * k)
  let y := basis p a one
  have hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) X x ≐ coeffZero p a := by
    refine (coeff_map_packed_eval _ q F R S p a r T x (basis q F one) (succ a) A posq posp hom).eqTrans ?_
    refine (packed_eval_point_congr p a r T (succ a) A gen).eqTrans ?_
    exact (coeff_power_one_of_red p a r T _ hp ha1 hr
      (monic_eval_reduced p a r T y (succ a) A posp)).eqSymm.eqTrans nil1
  have hW_add := congrInst2 (composeBody projectBody packedEvalBody) hroot.andE₂.andE₂.andE₂.andE₂ (.eqRefl x)
  refine hW_add.eqTrans ((coeff_map_add _ q F R S p a r T x (basis q F one) (coeffMul q F R S X C) hom).eqTrans ?_)
  have hmul : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
      (coeffMul q F R S X C) x ≐ coeffZero p a :=
    (coeff_map_mul _ q F R S p a r T x X C hom).eqTrans
      ((mul_pair_congr p a r T hz (.eqRefl _)).eqTrans (empty_left_product p a r T _))
  exact (sum_congr p a gen hmul).eqTrans
    (coeff_add_zero_of_red p a y posp (generator_reduced p a r T hp ha hr))

/-- Composite of `E → 𝒜'` (via `tower_inclusion_unit`) with `𝒜' → k` is coordinate reduction mod `p`,
for any unit `(U0, V0)` in `𝒜'`. -/
theorem tower_inclusion_residue_of_unit (p k F N A D E a S T U0 V0 S₂ s e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (packedEval q F R S W a e) x ≐
      coeffScale p a one e := by
  intro q R u0 W r x
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have rW := tower_root_residue_of_unit p k F N A D E a S T U0 V0 S₂ s
    hp hk hF hFD size ha hIE haN hA1 high inv sepk
  refine (coeff_map_packed_eval _ q F R S p a r T x W a e posq posp data.andE₁).eqTrans ?_
  exact (packed_eval_point_congr p a r T a e rW).eqTrans (monic_eval_self p a r T e hp ha hr)

omit [ModularCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Evaluating a polynomial of degree `< a ≤ F` at the generator `Y = basis q F one` is
independent of the defining relation `R, S`. -/
theorem packed_eval_low_relation_indep (q F R S a e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (haF : Γ ⊢[PRAAx] le a F) :
    Γ ⊢[PRAAx] packedEval q F R S (basis q F one) a e ≐
      packedEval q F zero zero (basis q F one) a e := by
  unfold packedEval
  refine fold_congr packedEvalTerm packedEvalTerm q F a _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, haF] using [subst_crossData, subst_coeffZero, subst_basis]
  ipra_scope i sh Δ shifting [q, F, R, S, a, e]
  have hiF : Δ ⊢[PRAAx] lt i F' := lt_of_lt_of_le hi haF
  have h0 : Δ ⊢[PRAAx] lt zero (pw q' F') := pw_one_le (le_trans Common.one_le_two hq) F'
  have hp1 := generator_power q' F' R' S' i hq hF hR hiF
  have hp0 := generator_power q' F' zero zero i hq hF h0 hiF
  exact (monic_eval_term q' F' R' S' (basis q' F' one) e' i).eqTrans
    ((scalar_right_congr q' F' (entry e' i) (hp1.eqTrans hp0.eqSymm)).eqTrans
      (monic_eval_term q' F' zero zero (basis q' F' one) e' i).eqSymm)

/-- Constructive `D`-th root unit adjustment inside the tower packet `𝒜'`:
given units `(U0, V0)` and `(U1, V1)` having the same residue in `k = (ℤ/p)[ȳ]/(f₀)` and
`rem (D · dInv) q = 1`, builds reduced units `(t, tInv)` and adjusted parameter `Xtilde := t · X`
such that `t · tInv = 1`, `tInv · Xtilde = X`, and `Xtilde^D = p • U1`. -/
theorem tower_unit_adjust (p k F N A D E a S T U0 V0 U1 V1 S₂ dInv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hDd : Γ ⊢[PRAAx] rem (D * dInv) (pw p k) ≐ one)
    (inv0 :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S)
    (inv1 :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U1 V1 ≐ coeffUnit q F R S)
    (hsame :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) U0 x ≐
        inst2 (composeBody projectBody packedEvalBody) U1 x) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let c := coeffMul q F R S U1 V0
    let cInv := coeffMul q F R S V1 U0
    let diff := coeffSub q F (coeffUnit q F R S) c
    let b0 := towerCofactor p q F R S S₂ N A a one E a V0 diff
    let a0 := coeffMul q F R S cInv b0
    let t := dthRootT q F R S D dInv cInv X a0 (D * k)
    let tInv := coeffMul q F R S (coeffPower q F R S t (pred D)) cInv
    let Xtilde := coeffMul q F R S t X
    Γ ⊢[PRAAx] coeffScale q F one t ≐ t ⋏
      coeffScale q F one tInv ≐ tInv ⋏
      coeffMul q F R S t tInv ≐ coeffUnit q F R S ⋏
      coeffMul q F R S tInv Xtilde ≐ X ⋏
      coeffPower q F R S Xtilde D ≐ coeffScale q F p U1 := by
  intro q R X c cInv diff b0 a0 t tInv Xtilde
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have hD : Γ ⊢[PRAAx] le one D := le_congr (.eqRefl one) hIE (le_add_right one E)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have selfq : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have hom := data.andE₁
  have hu : Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S :=
    coeff_unit_one q F R S hq hF1 hR
  have hV0_U0 : Γ ⊢[PRAAx] coeffMul q F R S V0 U0 ≐ coeffUnit q F R S :=
    (coeff_mul_comm q F R S V0 U0 posq hF1).eqTrans inv0
  have hccInv : Γ ⊢[PRAAx] coeffMul q F R S c cInv ≐ coeffUnit q F R S :=
    (coeff_mul_pair_swap q F R S U1 V0 V1 U0 hq hF1 hR).eqTrans
      ((mul_pair_congr q F R S inv1 hV0_U0).eqTrans (unit_square q F R S hq hF1 hR))
  have hres_c : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffUnit q F R S) x ≐
      inst2 (composeBody projectBody packedEvalBody) c x := by
    have h_u0v0 : Γ ⊢[PRAAx] coeffUnit p a r T ≐
        inst2 (composeBody projectBody packedEvalBody) (coeffMul q F R S U0 V0) x :=
      ((congrInst2 (composeBody projectBody packedEvalBody) inv0 (.eqRefl x)).eqTrans
        hom.andE₂.andE₁).eqSymm
    refine hom.andE₂.andE₁.eqTrans (h_u0v0.eqTrans ?_)
    refine (coeff_map_mul _ q F R S p a r T x U0 V0 hom).eqTrans ?_
    exact (mul_pair_congr p a r T hsame (.eqRefl _)).eqTrans
      (coeff_map_mul _ q F R S p a r T x U1 V0 hom).eqSymm
  have hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) diff x ≐ coeffZero p a :=
    coeff_map_difference (composeBody projectBody packedEvalBody) p q F R S a r T x
      (coeffUnit q F R S) c hp hq hpred hF1 hR ha1 hr hom hres_c
  have kl := tower_kernel_lift_monic p q F a N A D one E a S T U0 V0 S₂ diff
    hp hq hd hpred hF hFD size ha (one_mul a) hIE haN lead high inv0 hz
  have hX_red : Γ ⊢[PRAAx] coeffScale q F one X ≐ X := monic_eval_reduced q F R S _ _ _ posq
  have hpow1 : Γ ⊢[PRAAx] coeffPower q F R S X one ≐ X := coeff_power_one_of_red q F R S X hq hF1 hR hX_red
  have hshift : Γ ⊢[PRAAx] diff ≐ coeffMul q F R S X b0 :=
    (coeff_sub_red q F (coeffUnit q F R S) c posq hu).eqSymm.eqTrans
      (kl.eqTrans (mul_pair_congr q F R S hpow1 (.eqRefl b0)))
  have hsuccA_N : Γ ⊢[PRAAx] le (succ a) N :=
    le_trans (Common.succ_le_succ (le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))))
      (le_of_lt size)
  have hrootX : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    tower_parameter_power p k F N A D a S U0 hq hF hFD size hsuccA_N
      (scalar_image_vanish q q F N A a posq posq selfq high)
      (scalar_image_top q q F R S N A a hq posq selfq hF1 hR haN lead)
  have hnilX : Γ ⊢[PRAAx] coeffPower q F R S X (D * k) ≐ coeffZero q F :=
    coeff_parameter_nilpotent p k F R S X D U0 hq hF1 hR hrootX
  have hc_red : Γ ⊢[PRAAx] coeffScale q F one c ≐ c := one_product q F R S U1 V0 posq
  have hrt := dth_root_of_nilpotent_shift q F R S D dInv c cInv X (D * k) b0
    hq hF1 hR hD hDd hX_red hnilX hc_red hccInv hshift
  have ht_red := hrt.andE₁
  have htInv_red := hrt.andE₂.andE₁
  have ht_tInv := hrt.andE₂.andE₂.andE₁
  have htD_c := hrt.andE₂.andE₂.andE₂
  have htInv_Xtilde : Γ ⊢[PRAAx] coeffMul q F R S tInv Xtilde ≐ X :=
    (coeff_mul_assoc q F R S tInv t X hq hF1 hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S ((coeff_mul_comm q F R S tInv t posq hF1).eqTrans ht_tInv) (.eqRefl X)).eqTrans
        (coeff_unit_mul_of_red q F R S X hq hF1 hR hX_red))
  have hXtildeD : Γ ⊢[PRAAx] coeffPower q F R S Xtilde D ≐ coeffScale q F p U1 := by
    have h1 := coeff_power_product q F R S t X D hq hF1 hR
    have h2 := mul_pair_congr q F R S htD_c hrootX
    have h3 := coeff_scalar_right q F R S p c U0 posq hF1
    have h4 : Γ ⊢[PRAAx] coeffMul q F R S c U0 ≐ coeffMul q F R S U1 (coeffUnit q F R S) :=
      (coeff_mul_assoc q F R S U1 V0 U0 hq hF1 hR).eqTrans (mul_pair_congr q F R S (.eqRefl U1) hV0_U0)
    have h5 : Γ ⊢[PRAAx] coeffMul q F R S U1 (coeffUnit q F R S) ≐ coeffScale q F one U1 :=
      (coeff_mul_comm q F R S U1 (coeffUnit q F R S) posq hF1).eqTrans (monic_unit_action q F R S U1 hq hF1 hR)
    have h6 := (scale_mul q F p one U1 posq).eqTrans (coeff_scale_congr_scalar q F U1 (Common.mul_one_right p))
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans ((scalar_right_congr q F p (h4.eqTrans h5)).eqTrans h6)))
  exact .andI ht_red (.andI htInv_red (.andI ht_tInv (.andI htInv_Xtilde hXtildeD)))

private theorem tower_base_residue_at (p q a N A S0 T e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N) :
    let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x := pairT (pairT p a) (packedEvalData p a r T (basis p a one) a)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) e x ≐ coeffScale p a one e := by
  intro r x
  have posp := le_trans Common.one_le_two hp
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have _ := tower_base_residue_hom p q a N A S0 T hp hq hd ha haN
  refine (compose_body projectBody packedEvalBody e (pairT p a) _).eqTrans ?_
  refine (congrInst2 packedEvalBody (project_body p a e) (.eqRefl _)).eqTrans ?_
  refine (monic_eval_at p a r T (basis p a one) a (scalarVector p a one e)).eqTrans ?_
  refine (packed_eval_scalar_vector p a r T (basis p a one) a one e posp).eqTrans ?_
  exact (scalar_right_congr p a one (monic_eval_self p a r T e hp ha hr)).eqTrans
    (coeff_scale_one_scale p a one e posp)

/-- End-to-end `D`-th root unit adjustment in the tower over any unit `(u_E, v_E)` of
`E = (ℤ/q)[w]/(f₀)`: seeds `U0` relation-independently from `u_E(Y)`, obtains its inverse `V0`
in `𝒜'` via `tower_parameter_unit`, embeds `E → 𝒜'` at the Hensel root `W` via
`tower_inclusion_unit`, and constructs `(t, tInv, Xtilde := t · X)` with `Xtilde^D = p • u_E(W)`. -/
theorem tower_unit_adjust_at_root (p k F N A D E a S S0 T S₂ s u_E v_E dInv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hDd : Γ ⊢[PRAAx] rem (D * dInv) (pw p k) ≐ one)
    (huv_E :
      let q := pw p k
      let R0 := generatorRelation q a (residueVector q a A)
      Γ ⊢[PRAAx] coeffMul q a R0 S0 u_E v_E ≐ coeffUnit q a R0 S0)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let U0 := packedEval q F zero zero (basis q F one) a u_E
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let w0 := packedEval q F zero zero Y a v_E
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0)
    let tY := packedEval q F R S Y (E * a) (scalarQuotient q S₂ N A a d (E * a))
    let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E * a))
    let m := coeffMul q F R S tY X
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
    let V0 := coeffMul q F R S (coeffMul q F R S w0 G) (geometric q F R S (coeffScale q F p h₂) k)
    let u0 := packedEval q F R S Y a s
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let U1 := packedEval q F R S W a u_E
    let V1 := packedEval q F R S W a v_E
    let R0 := generatorRelation q a (residueVector q a A)
    let c := coeffMul q F R S U1 V0
    let cInv := coeffMul q F R S V1 U0
    let diff := coeffSub q F (coeffUnit q F R S) c
    let b0 := towerCofactor p q F R S S₂ N A a one E a V0 diff
    let a0 := coeffMul q F R S cInv b0
    let t := dthRootT q F R S D dInv cInv X a0 (D * k)
    let tInv := coeffMul q F R S (coeffPower q F R S t (pred D)) cInv
    let Xtilde := coeffMul q F R S t X
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) ⋏
      coeffScale q F one t ≐ t ⋏
      coeffScale q F one tInv ≐ tInv ⋏
      coeffMul q F R S t tInv ≐ coeffUnit q F R S ⋏
      coeffMul q F R S tInv Xtilde ≐ X ⋏
      coeffPower q F R S Xtilde D ≐ coeffScale q F p U1 := by
  intro q U0 R Y X w0 d tY H m G h₂ V0 u0 W U1 V1 R0 c cInv diff b0 a0 t tInv Xtilde
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hD : Γ ⊢[PRAAx] le one D := le_congr (.eqRefl one) hIE (le_add_right one E)
  have haF : Γ ⊢[PRAAx] le a F := le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have hom_res := data.andE₁
  have gen_res := data.andE₂.andE₁
  have hres_low : ∀ e : PTm n,
      Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (packedEval q F zero zero Y a e) x ≐ coeffScale p a one e := fun e => by
    have hlow := packed_eval_low_relation_indep q F R S a e hq hF hR haF
    have hev := coeff_map_packed_eval _ q F R S p a r T x Y a e posq posp hom_res
    exact (congrInst2 (composeBody projectBody packedEvalBody) hlow.eqSymm (.eqRefl x)).eqTrans
      (hev.eqTrans ((packed_eval_point_congr p a r T a e gen_res).eqTrans
        (monic_eval_self p a r T e hp ha hr)))
  have hbase_unit : Γ ⊢[PRAAx] coeffMul p a r T (coeffScale p a one u_E) (coeffScale p a one v_E) ≐
      coeffUnit p a r T := by
    have hom_base := tower_base_residue_hom p q a N A S0 T hp hq hd ha (le_of_lt haN)
    let x_E := pairT (pairT p a) (packedEvalData p a r T (basis p a one) a)
    have h1 : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (coeffMul q a R0 S0 u_E v_E) x_E ≐ coeffUnit p a r T :=
      (congrInst2 (composeBody projectBody packedEvalBody) huv_E (.eqRefl x_E)).eqTrans
        hom_base.andE₂.andE₁
    have hmul_E := (coeff_map_mul _ q a R0 S0 p a r T x_E u_E v_E hom_base).eqSymm.eqTrans h1
    have hu_b := tower_base_residue_at p q a N A S0 T u_E hp hq hd ha (le_of_lt haN)
    have hv_b := tower_base_residue_at p q a N A S0 T v_E hp hq hd ha (le_of_lt haN)
    exact (mul_pair_congr p a r T hu_b.eqSymm hv_b.eqSymm).eqTrans hmul_E
  have hresid : Γ ⊢[PRAAx] coeffMul p a r T
      (inst2 (composeBody projectBody packedEvalBody) U0 x)
      (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T :=
    (mul_pair_congr p a r T (hres_low u_E) (hres_low v_E)).eqTrans hbase_unit
  have inv0 : Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S :=
    tower_parameter_unit p k F N A D E a S T U0 S₂ w0
      hp hk hF hFD size ha hIE haN lead high hresid
  have hom_emb : Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) :=
    tower_inclusion_unit p k F N A D E a S S0 T U0 V0 S₂ s
      hp hk hF hFD size ha hIE haN hA1 high inv0 sepk
  let xW := packedEvalData q F R S W a
  have hU1_eval : Γ ⊢[PRAAx] U1 ≐ inst2 packedEvalBody u_E xW := (monic_eval_at q F R S W a u_E).eqSymm
  have hV1_eval : Γ ⊢[PRAAx] V1 ≐ inst2 packedEvalBody v_E xW := (monic_eval_at q F R S W a v_E).eqSymm
  have inv1 : Γ ⊢[PRAAx] coeffMul q F R S U1 V1 ≐ coeffUnit q F R S :=
    (mul_pair_congr q F R S hU1_eval hV1_eval).eqTrans
      ((coeff_map_mul packedEvalBody q a R0 S0 q F R S xW u_E v_E hom_emb).eqSymm.eqTrans
        ((congrInst2 packedEvalBody huv_E (.eqRefl xW)).eqTrans hom_emb.andE₂.andE₁))
  have rU1 := tower_inclusion_residue_of_unit p k F N A D E a S T U0 V0 S₂ s u_E
    hp hk hF hFD size ha hIE haN hA1 high inv0 sepk
  have hsame : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) U0 x ≐
      inst2 (composeBody projectBody packedEvalBody) U1 x :=
    (hres_low u_E).eqTrans rU1.eqSymm
  have hadj := tower_unit_adjust p k F N A D E a S T U0 V0 U1 V1 S₂ dInv
    hp hk hF hFD size ha hIE haN hA1 high hDd inv0 inv1 hsame
  exact .andI hom_emb hadj

end TowerUnitAdjustment

/-! ## Section 3: Ramified Quadratic Base Over Arbitrary Unramified Unit -/

section RamifiedQuadraticBase

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- Pure algebraic quadratic identity in any monic packet: given `I + I = D`, `B · C = 1`, and
`X^D = p • (-C²)`, the element `P := -(B · X^I)` satisfies `P² = -(p • 1)`, `B · X^I = -P`, and
`(-C²) · (-B²) = 1`. Needs no coprimality assumption on `p` or `D`. -/
theorem tower_ramified_quadratic_of_eq (p q F R S I D X B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hID : Γ ⊢[PRAAx] I + I ≐ D)
    (hB_red : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (hBC : Γ ⊢[PRAAx] coeffMul q F R S B C ≐ coeffUnit q F R S)
    (hXD : Γ ⊢[PRAAx] coeffPower q F R S X D ≐
      coeffScale q F p (coeffNeg q F (coeffMul q F R S C C))) :
    let P := coeffNeg q F (coeffMul q F R S B (coeffPower q F R S X I))
    Γ ⊢[PRAAx] coeffScale q F one P ≐ P ⋏
      coeffMul q F R S P P ≐ coeffNeg q F (coeffScale q F p (coeffUnit q F R S)) ⋏
      coeffMul q F R S B (coeffPower q F R S X I) ≐ coeffNeg q F P ⋏
      coeffMul q F R S (coeffNeg q F (coeffMul q F R S C C))
        (coeffNeg q F (coeffMul q F R S B B)) ≐ coeffUnit q F R S := by
  intro P
  have pos := le_trans Common.one_le_two hq
  have hP_red : Γ ⊢[PRAAx] coeffScale q F one P ≐ P := coeff_neg_red q F _ pos
  have hBX_eq : Γ ⊢[PRAAx] coeffMul q F R S B (coeffPower q F R S X I) ≐ coeffNeg q F P :=
    (coeff_neg_neg_of_red q F _ pos (one_product q F R S _ _ pos)).eqSymm
  have hCB : Γ ⊢[PRAAx] coeffMul q F R S C B ≐ coeffUnit q F R S :=
    (coeff_mul_comm q F R S C B pos hF).eqTrans hBC
  have hB2C2 : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S B B) (coeffMul q F R S C C) ≐
      coeffUnit q F R S :=
    (coeff_mul_pair_swap q F R S B B C C hq hF hR).eqTrans
      ((mul_pair_congr q F R S hBC hBC).eqTrans (unit_square q F R S hq hF hR))
  have hneg_inv : Γ ⊢[PRAAx] coeffMul q F R S (coeffNeg q F (coeffMul q F R S C C))
      (coeffNeg q F (coeffMul q F R S B B)) ≐ coeffUnit q F R S :=
    (rb_mul_neg_neg q F R S (coeffMul q F R S C C) (coeffMul q F R S B B) pos hF).eqTrans
      ((coeff_mul_pair_swap q F R S C C B B hq hF hR).eqTrans
        ((mul_pair_congr q F R S hCB hCB).eqTrans (unit_square q F R S hq hF hR)))
  have hP2 : Γ ⊢[PRAAx] coeffMul q F R S P P ≐
      coeffNeg q F (coeffScale q F p (coeffUnit q F R S)) := by
    have hnn := rb_mul_neg_neg q F R S (coeffMul q F R S B (coeffPower q F R S X I))
      (coeffMul q F R S B (coeffPower q F R S X I)) pos hF
    have hsw := coeff_mul_pair_swap q F R S B (coeffPower q F R S X I) B (coeffPower q F R S X I) hq hF hR
    have hpow := (coeff_power_add q F R S X I I hq hF hR).eqSymm.eqTrans
      ((coeff_power_congr q F R S (.eqRefl X) hID).eqTrans hXD)
    have hstep1 := hnn.eqTrans (hsw.eqTrans (mul_pair_congr q F R S (.eqRefl _) hpow))
    have hstep2 : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S B B)
        (coeffScale q F p (coeffNeg q F (coeffMul q F R S C C))) ≐
        coeffScale q F p (coeffNeg q F (coeffMul q F R S (coeffMul q F R S B B) (coeffMul q F R S C C))) :=
      (coeff_scalar_right q F R S p _ _ pos hF).eqTrans
        (scalar_right_congr q F p (rb_mul_neg_right q F R S _ _ pos hF))
    exact hstep1.eqTrans (hstep2.eqTrans
      ((scalar_right_congr q F p (rb_neg_congr q F hB2C2)).eqTrans (rb_scale_neg q F p _ pos)))
  have _ := hB_red
  exact .andI hP_red (.andI hP2 (.andI hBX_eq hneg_inv))

/-- Full ramified quadratic base over an arbitrary unramified unit `(b_π, c_π)` of `E = (ℤ/q)[w]/(f₀)`
(`b_π · c_π = 1`), with `D = I + I` and `rem (D · dInv) q = 1`: constructs `hom : E → 𝒜'`, the adjusted
parameter `Xtilde` with `Xtilde^D = p • (-C_emb²)`, and `P = -(B_emb · Xtilde^I)` satisfying
`P² = -p` and `B_emb · Xtilde^I = -P`. -/
theorem tower_ramified_quadratic_unit (p k F N A D I E a S S0 T S₂ s b_pi c_pi dInv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D) (hID : Γ ⊢[PRAAx] I + I ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hDd : Γ ⊢[PRAAx] rem (D * dInv) (pw p k) ≐ one)
    (hbc_E :
      let q := pw p k
      let R0 := generatorRelation q a (residueVector q a A)
      Γ ⊢[PRAAx] coeffMul q a R0 S0 b_pi c_pi ≐ coeffUnit q a R0 S0)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let u_E := coeffNeg q a (coeffMul q a R0 S0 c_pi c_pi)
    let v_E := coeffNeg q a (coeffMul q a R0 S0 b_pi b_pi)
    let U0 := packedEval q F zero zero (basis q F one) a u_E
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let w0 := packedEval q F zero zero Y a v_E
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0)
    let tY := packedEval q F R S Y (E * a) (scalarQuotient q S₂ N A a d (E * a))
    let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E * a))
    let m := coeffMul q F R S tY X
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
    let V0 := coeffMul q F R S (coeffMul q F R S w0 G) (geometric q F R S (coeffScale q F p h₂) k)
    let u0 := packedEval q F R S Y a s
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let B_emb := packedEval q F R S W a b_pi
    let C_emb := packedEval q F R S W a c_pi
    let U1 := packedEval q F R S W a u_E
    let V1 := packedEval q F R S W a v_E
    let c := coeffMul q F R S U1 V0
    let cInv := coeffMul q F R S V1 U0
    let diff := coeffSub q F (coeffUnit q F R S) c
    let b0 := towerCofactor p q F R S S₂ N A a one E a V0 diff
    let a0 := coeffMul q F R S cInv b0
    let t := dthRootT q F R S D dInv cInv X a0 (D * k)
    let tInv := coeffMul q F R S (coeffPower q F R S t (pred D)) cInv
    let Xtilde := coeffMul q F R S t X
    let P := coeffNeg q F (coeffMul q F R S B_emb (coeffPower q F R S Xtilde I))
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) ⋏
      coeffScale q F one t ≐ t ⋏
      coeffScale q F one tInv ≐ tInv ⋏
      coeffMul q F R S t tInv ≐ coeffUnit q F R S ⋏
      coeffMul q F R S tInv Xtilde ≐ X ⋏
      coeffPower q F R S Xtilde D ≐
        coeffScale q F p (coeffNeg q F (coeffMul q F R S C_emb C_emb)) ⋏
      coeffScale q F one P ≐ P ⋏
      coeffMul q F R S P P ≐ coeffNeg q F (coeffScale q F p (coeffUnit q F R S)) ⋏
      coeffMul q F R S B_emb (coeffPower q F R S Xtilde I) ≐ coeffNeg q F P := by
  intro q R0 u_E v_E U0 R Y X w0 d tY H m G h₂ V0 u0 W B_emb C_emb U1 V1
    c cInv diff b0 a0 t tInv Xtilde P
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hcb_E : Γ ⊢[PRAAx] coeffMul q a R0 S0 c_pi b_pi ≐ coeffUnit q a R0 S0 :=
    (coeff_mul_comm q a R0 S0 c_pi b_pi posq ha1).eqTrans hbc_E
  have huv_E : Γ ⊢[PRAAx] coeffMul q a R0 S0 u_E v_E ≐ coeffUnit q a R0 S0 :=
    (rb_mul_neg_neg q a R0 S0 (coeffMul q a R0 S0 c_pi c_pi) (coeffMul q a R0 S0 b_pi b_pi) posq ha1).eqTrans
      ((coeff_mul_pair_swap q a R0 S0 c_pi c_pi b_pi b_pi hq ha1 hR0).eqTrans
        ((mul_pair_congr q a R0 S0 hcb_E hcb_E).eqTrans (unit_square q a R0 S0 hq ha1 hR0)))
  have hadj := tower_unit_adjust_at_root p k F N A D E a S S0 T S₂ s u_E v_E dInv
    hp hk hF hFD size ha hIE haN hA1 high hDd huv_E sepk
  have hom_emb := hadj.andE₁
  have ht_red := hadj.andE₂.andE₁
  have htInv_red := hadj.andE₂.andE₂.andE₁
  have ht_tInv := hadj.andE₂.andE₂.andE₂.andE₁
  have htInv_Xtilde := hadj.andE₂.andE₂.andE₂.andE₂.andE₁
  have hXtildeD := hadj.andE₂.andE₂.andE₂.andE₂.andE₂
  let xW := packedEvalData q F R S W a
  have hB_red : Γ ⊢[PRAAx] coeffScale q F one B_emb ≐ B_emb := monic_eval_reduced q F R S W a b_pi posq
  have hBC : Γ ⊢[PRAAx] coeffMul q F R S B_emb C_emb ≐ coeffUnit q F R S :=
    (mul_pair_congr q F R S (monic_eval_at q F R S W a b_pi).eqSymm
      (monic_eval_at q F R S W a c_pi).eqSymm).eqTrans
      ((coeff_map_mul packedEvalBody q a R0 S0 q F R S xW b_pi c_pi hom_emb).eqSymm.eqTrans
        ((congrInst2 packedEvalBody hbc_E (.eqRefl xW)).eqTrans hom_emb.andE₂.andE₁))
  have hU1_eq : Γ ⊢[PRAAx] U1 ≐ coeffNeg q F (coeffMul q F R S C_emb C_emb) :=
    (monic_eval_at q F R S W a u_E).eqSymm.eqTrans
      ((coeff_map_neg packedEvalBody q a R0 S0 q F R S xW (coeffMul q a R0 S0 c_pi c_pi)
        hq ha1 hR0 hq hF1 hR hom_emb).eqTrans
        (rb_neg_congr q F ((coeff_map_mul packedEvalBody q a R0 S0 q F R S xW c_pi c_pi hom_emb).eqTrans
          (mul_pair_congr q F R S (monic_eval_at q F R S W a c_pi)
            (monic_eval_at q F R S W a c_pi)))))
  have hXtildeD' : Γ ⊢[PRAAx] coeffPower q F R S Xtilde D ≐
      coeffScale q F p (coeffNeg q F (coeffMul q F R S C_emb C_emb)) :=
    hXtildeD.eqTrans (scalar_right_congr q F p hU1_eq)
  have hquad := tower_ramified_quadratic_of_eq p q F R S I D Xtilde B_emb C_emb
    hq hF1 hR hID hB_red hBC hXtildeD'
  exact .andI hom_emb (.andI ht_red (.andI htInv_red (.andI ht_tInv
    (.andI htInv_Xtilde (.andI hXtildeD' (.andI hquad.andE₁ (.andI hquad.andE₂.andE₁ hquad.andE₂.andE₂.andE₁)))))))

omit [PackedMonicCoefficients] in
/-- Direct scalar-unit ramified quadratic base in the tower (no `p ∤ D` assumption required;
works for all `p ≥ 2` and any residue field degree `a ≥ 2`): for `I + I = D` and scalars `b, c`
with `b · c ≡ 1 (mod p^k)`, builds the tower packet with `X^D = p • (-C²)` and `P = -(B · X^I)`
satisfying `P² = -p` and `B · X^I = -P`. -/
theorem tower_ramified_quadratic_scalar (p k F N A D I a S b c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hD : Γ ⊢[PRAAx] le one D) (hID : Γ ⊢[PRAAx] I + I ≐ D) (haN : Γ ⊢[PRAAx] le a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hbc : Γ ⊢[PRAAx] rem (b * c) (pw p k) ≐ one) :
    let q := pw p k
    let U0 := coeffNeg q F (coeffScale q F (c * c) (basis q F zero))
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let B := coeffScale q F b (basis q F zero)
    let C := coeffScale q F c (basis q F zero)
    let P := coeffNeg q F (coeffMul q F R S B (coeffPower q F R S X I))
    Γ ⊢[PRAAx] coeffPower q F R S X D ≐
        coeffScale q F p (coeffNeg q F (coeffMul q F R S C C)) ⋏
      coeffScale q F one P ≐ P ⋏
      coeffMul q F R S P P ≐ coeffNeg q F (coeffScale q F p (coeffUnit q F R S)) ⋏
      coeffMul q F R S B (coeffPower q F R S X I) ≐ coeffNeg q F P ⋏
      coeffMul q F R S B C ≐ coeffUnit q F R S := by
  intro q U0 R X B C P
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have selfq : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hB_red : Γ ⊢[PRAAx] coeffScale q F one B ≐ B := coeff_scale_one_scale q F b _ posq
  have hub : Γ ⊢[PRAAx] coeffUnit q F R S ≐ basis q F zero := MonicCoefficients.unit_basis q F R S hq hF1 hR
  have hBC : Γ ⊢[PRAAx] coeffMul q F R S B C ≐ coeffUnit q F R S :=
    (coeff_mul_comm q F R S B C posq hF1).eqTrans (monic_scalar_unit_inverse q F R S c b hq hF1 hR
      ((congrAp2 remF (mul_comm c b) (.eqRefl q)).eqTrans hbc))
  have hCC : Γ ⊢[PRAAx] coeffMul q F R S C C ≐ coeffScale q F (c * c) (basis q F zero) := by
    have h1 := coeff_scalar_left q F R S c (basis q F zero) (coeffScale q F c (basis q F zero)) posq
    have h2 := scalar_right_congr q F c (coeff_scalar_right q F R S c (basis q F zero) (basis q F zero) posq hF1)
    have hsq : Γ ⊢[PRAAx] coeffMul q F R S (basis q F zero) (basis q F zero) ≐ basis q F zero :=
      ((mul_pair_congr q F R S hub.eqSymm hub.eqSymm).eqTrans (unit_square q F R S hq hF1 hR)).eqTrans hub
    exact h1.eqTrans (h2.eqTrans ((scale_mul q F c c _ posq).eqTrans (scalar_right_congr q F (c * c) hsq)))
  have hU0_eq : Γ ⊢[PRAAx] U0 ≐ coeffNeg q F (coeffMul q F R S C C) := rb_neg_congr q F hCC.eqSymm
  have haF : Γ ⊢[PRAAx] le a F := le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))
  have hsuccA_N : Γ ⊢[PRAAx] le (succ a) N := le_trans (Common.succ_le_succ haF) (le_of_lt size)
  have _ := haN
  have hXD0 : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    tower_parameter_power p k F N A D a S U0 hq hF hFD size hsuccA_N
      (scalar_image_vanish q q F N A a posq posq selfq high)
      (scalar_image_top q q F R S N A a hq posq selfq hF1 hR hsuccA_N lead)
  have hXD : Γ ⊢[PRAAx] coeffPower q F R S X D ≐
      coeffScale q F p (coeffNeg q F (coeffMul q F R S C C)) :=
    hXD0.eqTrans (scalar_right_congr q F p hU0_eq)
  have hquad := tower_ramified_quadratic_of_eq p q F R S I D X B C hq hF1 hR hID hB_red hBC hXD
  exact .andI hXD (.andI hquad.andE₁ (.andI hquad.andE₂.andE₁ (.andI hquad.andE₂.andE₂.andE₁ hBC)))

end RamifiedQuadraticBase

#print axioms dthRootT_reduced
#print axioms dth_root_of_nilpotent_shift
#print axioms tower_root_residue_of_unit
#print axioms tower_inclusion_residue_of_unit
#print axioms packed_eval_low_relation_indep
#print axioms tower_unit_adjust
#print axioms tower_unit_adjust_at_root
#print axioms tower_ramified_quadratic_of_eq
#print axioms tower_ramified_quadratic_unit
#print axioms tower_ramified_quadratic_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
