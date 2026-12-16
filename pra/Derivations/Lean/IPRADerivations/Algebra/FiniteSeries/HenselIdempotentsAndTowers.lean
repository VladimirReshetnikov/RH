import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.TowerKernel

/-! # Characteristic-free Hensel idempotent lifting, Peirce decompositions, and ramified towers

General algebraic extensions of `HenselRootsAndUnits` and `TowerKernel` over `[Coefficients]`,
`[ModularCoefficients]`, `[UnitalCoefficients]` (with zero `GRH` dependencies):

- **Section 1 (`IdempotentLifting`)**: Characteristic-free quadratic Newton/Hensel lifting for
  idempotents (`idemNext e = e + (e^2 - e)(1 - 2e) = 3e^2 - 2e^3`, valid in every commutative ring
  including characteristic `2`) with quadratic error witness recurrence (`idem_hensel_lift`),
  uniqueness (`idem_hensel_unique`), nilpotent-product orthogonality
  (`idem_orthogonal_of_nilpotent_prod`), complements and Peirce splitting (`idem_complement`,
  `idem_peirce_split`), orthogonal sums and complete finite orthogonal idempotent systems
  (`idem_finite_sum_idem`, `idem_finite_sum_complete`, `idem_lift_family`,
  `idem_peirce_decompose_family`), `coeffHom` functoriality (`hom_preserves_idem_lift`), and
  `p`-adic/parameter specializations (`padic_idem_lift`, `parameter_idem_lift`).
- **Section 2 (`TowerUnramifiedLift`)**: Lifting unramified roots modulo `X` in ramified towers
  `X^D = p • U0` from mod-`(p, X)` derivative inverses (`parameter_deriv_inv_of_mod_p_X`,
  `tower_unramified_root_lift`, `tower_unramified_monic_power`, `tower_unramified_root_unique`),
  Frobenius compatibility under mod-`p` homomorphisms (`tower_root_hom_eval`,
  `tower_root_mod_p_eq_frobenius`), polynomial uniformizer normalization and `TowerKernel` descent
  (`tower_poly_uniformizer_normalize`, `tower_kernel_of_normalized_uniformizer`), scalar polynomial
  Cauchy multiplication and modulo-root evaluation (`scalarPolyMul`, `packed_eval_scalarPolyMul`,
  `packed_eval_mod_root`), and transport of `H`-th roots of unity and separated powers along
  `coeffHom` (`hom_push_root_of_unity`, `hom_push_root_of_unity_separated`,
  `tower_root_of_unity_via_hom`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_up_shift_raw {m k : ℕ} (σ : Fin m → PTm k) (x : PTm m) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) x) =
      Syn.subst (fun i => var i.succ) (Syn.subst σ x) := by
  change Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem subst_inst_shift_raw {m : ℕ} (t x : PTm m) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i => var i.succ) x) = x :=
  Syn.subst_inst_shift t x

/-! ## Section 1: Characteristic-Free Hensel Idempotent Lifting & Peirce Decompositions -/

section IdempotentLifting

variable [Coefficients]

/-- Characteristic-free cubic Newton step for idempotents:
`e + (e^2 - e) · (1 - 2e) = 3e^2 - 2e^3`. -/
def idemNext (q F R S e : PTm n) :=
  coeffAdd q F e
    (coeffMul q F R S
      (coeffSub q F (coeffMul q F R S e e) e)
      (coeffSub q F (coeffUnit q F R S) (coeffScale q F two e)))

omit [Coefficients] in
ipra_subst idemNext [subst_coeffAdd, subst_coeffMul, subst_coeffSub, subst_coeffUnit, subst_coeffScale]

private def idemData (q F R S : PTm n) := pairT (pairT q F) (pairT R S)
omit [Coefficients] in
ipra_subst idemData

private def idemParam (q F R S e0 : PTm n) := pairT (idemData q F R S) e0
omit [Coefficients] in
ipra_subst idemParam [subst_idemData]

private def idemStart : PTm 1 := sndT (var 0)

private def idemStep : PTm 3 :=
  let p := fstT (var 2)
  let qF := fstT p; let rs := sndT p
  idemNext (fstT qF) (sndT qF) (fstT rs) (sndT rs) (var 1)

private def idemPair (q F R S e0 s : PTm n) :=
  ap2 (rec2 idemStart idemStep) s (idemParam q F R S e0)

omit [Coefficients] in
ipra_subst idemPair [subst_ap2, subst_idemParam]

/-- `s`-th Hensel idempotent lift iterate starting at `e0`. -/
def idemIter (q F R S e0 s : PTm n) := idemPair q F R S e0 s

omit [Coefficients] in
ipra_subst idemIter [subst_idemPair]

/-- The `0`-th idempotent lift iterate is `e0`. -/
theorem idemIter_zero (q F R S e0 : PTm n) :
    Γ ⊢[PRAAx] idemIter q F R S e0 zero ≐ e0 := by
  refine (rec2_zero idemStart idemStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 idemStart (idemParam q F R S e0) ≐ _
  ipra_eval [inst1, idemStart, idemParam]

/-- One step of `idemIter` applies `idemNext`. -/
theorem idemIter_succ (q F R S e0 s : PTm n) :
    Γ ⊢[PRAAx] idemIter q F R S e0 (succ s) ≐
      idemNext q F R S (idemIter q F R S e0 s) := by
  refine (rec2_succ idemStart idemStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 idemStep s (idemIter q F R S e0 s) (idemParam q F R S e0) ≐ _
  ipra_eval [idemStep, idemParam, idemData, subst_idemNext]

/-- One idempotent step preserves coordinate reduction when `e` is reduced. -/
theorem idem_step_red (q F R S e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (he : Γ ⊢[PRAAx] coeffScale q F one e ≐ e) :
    Γ ⊢[PRAAx] coeffScale q F one (idemNext q F R S e) ≐ idemNext q F R S e := by
  have pos := le_trans Common.one_le_two hq
  exact coeff_scale_one_add q F e _ pos he (one_product q F R S _ _ pos)

private theorem coeff_sub_telescope [ModularCoefficients] (q F A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffSub q F A B) (coeffSub q F B C) ≐ coeffSub q F A C := by
  refine (add_assoc_vec q F A (coeffNeg q F B) (coeffSub q F B C) hq).eqTrans ?_
  refine sum_congr q F (.eqRefl A) ?_
  refine (add_assoc_vec q F (coeffNeg q F B) B (coeffNeg q F C) hq).eqSymm.eqTrans ?_
  refine (sum_congr q F ((add_comm_vec q F (coeffNeg q F B) B).eqTrans
    (coeff_add_neg_of_red q F B hq hB)) (.eqRefl (coeffNeg q F C))).eqTrans ?_
  exact coeff_zero_add_of_red q F (coeffNeg q F C) hq (coeff_neg_red q F C hq)

private theorem coeff_sub_zero_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffSub q F A (coeffZero q F) ≐ A :=
  (sum_congr q F (.eqRefl A) (scalar_zero_vec q F (pred q))).eqTrans
    (coeff_add_zero_of_red q F A hq hA)

private theorem coeff_zero_sub_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSub q F (coeffZero q F) A ≐ coeffNeg q F A :=
  coeff_zero_add_of_red q F (coeffNeg q F A) hq (coeff_neg_red q F A hq)

private theorem coeff_neg_sub_of_red [ModularCoefficients] (q F A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] coeffNeg q F (coeffSub q F A B) ≐ coeffSub q F B A :=
  (coeff_neg_add q F A (coeffNeg q F B) hq).eqTrans
    ((sum_congr q F (.eqRefl _) (coeff_neg_neg_of_red q F B hq hB)).eqTrans
      (add_comm_vec q F (coeffNeg q F A) B))

/-- Difference of squares: `(A + B) · (A - B) = A^2 - B^2`. -/
theorem coeff_sq_sub_sq [ModularCoefficients] (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F A B) (coeffSub q F A B) ≐
      coeffSub q F (coeffMul q F R S A A) (coeffMul q F R S B B) := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  refine (add_mul_vec q F R S A B (coeffSub q F A B) pos).eqTrans ?_
  refine (sum_congr q F
    (coeff_mul_sub_right q F R S A A B pos hF)
    ((coeff_mul_sub_right q F R S B A B pos hF).eqTrans
      (coeffSub_congr q F (coeff_mul_comm q F R S B A pos hF) (.eqRefl (mul B B))))).eqTrans ?_
  exact coeff_sub_telescope q F (mul A A) (mul A B) (mul B B) pos (one_product q F R S A B pos)

private theorem coeff_sum_reduced_of_terms (f : PTm 2) (q F m x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hred : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffSum f q F m x) ≐ coeffSum f q F m x := by
  ipra_induct_upto m using [subst_coeffScale, subst_coeffSum]
  · ipra_rw [coeff_sum_zero] using [subst_coeffScale]
    exact scalar_zero_vec q F one
  · ipra_step [ih, hi] with [hq, hred] using [subst_coeffScale, subst_coeffSum, subst_inst2]
    ipra_scope k sh Δ shifting [q, F, m, x]
    have hterm : Δ ⊢[PRAAx] coeffScale q' F' one (inst2 f k x') ≐ inst2 f k x' := by
      ipra_elim hred at k with [hi] using
        [q', F', m', x', k, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffScale, subst_inst2]
    ipra_rw [coeff_sum_succ, scalar_sum_vec _ _ _ _ _ hq] using [subst_coeffScale]
    exact sum_congr _ _ ih hterm

/-- Exact single-step quadratic convergence for `e^2 - e` under `e' = e + (e^2 - e) · (1 - 2e)`:
`(e')^2 - e' = (e^2 - e)^2 · ((1 - 2e)^2 - 4 · 1)`. -/
theorem idem_step_quadratic [ModularCoefficients] [UnitalCoefficients]
    (q F R S e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (he : Γ ⊢[PRAAx] coeffScale q F one e ≐ e) :
    let mul := coeffMul q F R S
    let unit := coeffUnit q F R S
    let d := coeffSub q F (mul e e) e
    let t := coeffSub q F unit (coeffScale q F two e)
    let e' := idemNext q F R S e
    Γ ⊢[PRAAx] coeffSub q F (mul e' e') e' ≐
      mul (mul d d) (coeffSub q F (mul t t) (coeffScale q F (two + two) unit)) := by
  intro mul unit d t e'
  have pos := le_trans Common.one_le_two hq
  have hu := coeff_unit_one q F R S hq hF hR
  have hd_red : Γ ⊢[PRAAx] coeffScale q F one d ≐ d :=
    coeff_sub_red q F (mul e e) e pos (one_product q F R S e e pos)
  have ht_red : Γ ⊢[PRAAx] coeffScale q F one t ≐ t := coeff_sub_red q F unit _ pos hu
  have h2e_red : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F two e) ≐ coeffScale q F two e :=
    coeff_scale_one_scale q F two e pos
  have he'_red : Γ ⊢[PRAAx] coeffScale q F one e' ≐ e' := idem_step_red q F R S e hq he
  have hu_split : Γ ⊢[PRAAx] unit ≐ coeffAdd q F (coeffScale q F two e) t :=
    (coeff_sub_add_cancel_of_red q F unit (coeffScale q F two e) pos hu h2e_red).eqSymm.eqTrans
      (add_comm_vec q F t (coeffScale q F two e))
  have h1_sub_t : Γ ⊢[PRAAx] coeffSub q F unit t ≐ coeffScale q F two e :=
    (coeffSub_congr q F hu_split (.eqRefl t)).eqTrans
      (coeff_add_sub_cancel_of_red q F (coeffScale q F two e) t pos h2e_red ht_red)
  have h1_add_t : Γ ⊢[PRAAx] coeffAdd q F unit t ≐ coeffScale q F two (coeffSub q F unit e) := by
    refine (add_assoc_vec q F unit unit (coeffNeg q F (coeffScale q F two e)) pos).eqSymm.eqTrans ?_
    refine (sum_congr q F (coeff_scale_two_of_red q F unit pos hu).eqSymm
      (coeff_neg_scale q F two e pos)).eqTrans ?_
    exact (scalar_sum_vec q F two unit (coeffNeg q F e) pos).eqSymm
  have h_e_sub_ee : Γ ⊢[PRAAx] mul (coeffSub q F unit e) e ≐ coeffNeg q F d := by
    refine (coeff_mul_sub_left q F R S unit e e pos).eqTrans ?_
    refine (coeffSub_congr q F (coeff_unit_mul_of_red q F R S e hq hF hR he) (.eqRefl (mul e e))).eqTrans ?_
    exact (coeff_neg_sub_of_red q F (mul e e) e pos he).eqSymm
  have h4_mul : Γ ⊢[PRAAx] two * two ≐ two + two := by ipra_ring
  have h1_sub_t2 : Γ ⊢[PRAAx] coeffSub q F unit (mul t t) ≐ coeffNeg q F (coeffScale q F (two + two) d) := by
    refine (coeffSub_congr q F (unit_square q F R S hq hF hR).eqSymm (.eqRefl (mul t t))).eqTrans ?_
    refine (coeff_sq_sub_sq q F R S unit t hq hF).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S h1_add_t h1_sub_t).eqTrans ?_
    refine (coeff_scalar_left q F R S two (coeffSub q F unit e) (coeffScale q F two e) pos).eqTrans ?_
    refine (scalar_right_congr q F two (coeff_scalar_right q F R S two (coeffSub q F unit e) e pos hF)).eqTrans ?_
    refine (scale_mul q F two two (mul (coeffSub q F unit e) e) pos).eqTrans ?_
    refine (coeff_scale_congr_scalar q F _ h4_mul).eqTrans ?_
    exact (scalar_right_congr q F (two + two) h_e_sub_ee).eqTrans (coeff_neg_scale q F (two + two) d pos).eqSymm
  have ht_mul_2e : Γ ⊢[PRAAx] mul t (coeffScale q F two e) ≐ coeffSub q F t (mul t t) :=
    (mul_pair_congr q F R S (.eqRefl t) h1_sub_t.eqSymm).eqTrans
      ((coeff_mul_sub_right q F R S t unit t pos hF).eqTrans
        (coeffSub_congr q F (coeff_mul_unit_of_red q F R S t hq hF hR ht_red) (.eqRefl (mul t t))))
  have h1_2et : Γ ⊢[PRAAx] coeffAdd q F unit (mul t (coeffScale q F two e)) ≐
      coeffAdd q F t (coeffSub q F unit (mul t t)) := by
    refine (sum_congr q F (.eqRefl unit) ht_mul_2e).eqTrans ?_
    refine (add_assoc_vec q F unit t (coeffNeg q F (mul t t)) pos).eqSymm.eqTrans ?_
    refine (sum_congr q F (add_comm_vec q F unit t) (.eqRefl _)).eqTrans ?_
    exact add_assoc_vec q F t unit (coeffNeg q F (mul t t)) pos
  have he2_eq : Γ ⊢[PRAAx] mul e e ≐ coeffAdd q F e d :=
    (coeff_sub_add_cancel_of_red q F (mul e e) e pos (one_product q F R S e e pos) he).eqSymm.eqTrans
      (add_comm_vec q F d e)
  have h_2edt : Γ ⊢[PRAAx] mul (coeffScale q F two e) (mul d t) ≐ mul d (mul t (coeffScale q F two e)) := by
    refine (coeff_mul_comm q F R S (coeffScale q F two e) (mul d t) pos hF).eqTrans ?_
    exact coeff_mul_assoc q F R S d t (coeffScale q F two e) hq hF hR
  have hd_unit : Γ ⊢[PRAAx] mul d unit ≐ d := coeff_mul_unit_of_red q F R S d hq hF hR hd_red
  have h_mid1 : Γ ⊢[PRAAx] coeffAdd q F d (mul d (mul t (coeffScale q F two e))) ≐
      coeffAdd q F (mul d t) (coeffNeg q F (mul (mul d d) (coeffScale q F (two + two) unit))) := by
    refine (sum_congr q F hd_unit.eqSymm (.eqRefl _)).eqTrans ?_
    refine (mul_add_vec q F R S d unit (mul t (coeffScale q F two e)) pos).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S (.eqRefl d) h1_2et).eqTrans ?_
    refine (mul_add_vec q F R S d t (coeffSub q F unit (mul t t)) pos).eqTrans ?_
    refine sum_congr q F (.eqRefl (mul d t)) ?_
    refine (mul_pair_congr q F R S (.eqRefl d) h1_sub_t2).eqTrans ?_
    refine (coeff_mul_neg_right q F R S d (coeffScale q F (two + two) d) pos hF).eqTrans ?_
    refine coeffNeg_congr q F ?_
    exact (coeff_scalar_right q F R S (two + two) d d pos hF).eqTrans
      ((scalar_right_congr q F (two + two)
          (coeff_mul_unit_of_red q F R S (mul d d) hq hF hR (one_product q F R S d d pos))).eqSymm.eqTrans
        (coeff_scalar_right q F R S (two + two) (mul d d) unit pos hF).eqSymm)
  have h_mid : Γ ⊢[PRAAx] coeffAdd q F (mul e e) (mul (coeffScale q F two e) (mul d t)) ≐
      coeffAdd q F e' (coeffNeg q F (mul (mul d d) (coeffScale q F (two + two) unit))) :=
    (sum_congr q F he2_eq h_2edt).eqTrans
      ((add_assoc_vec q F e d (mul d (mul t (coeffScale q F two e))) pos).eqTrans
        ((sum_congr q F (.eqRefl e) h_mid1).eqTrans
          (add_assoc_vec q F e (mul d t) _ pos).eqSymm))
  have h_cross : Γ ⊢[PRAAx] coeffAdd q F (mul e (mul d t)) (mul (mul d t) e) ≐
      mul (coeffScale q F two e) (mul d t) := by
    refine (sum_congr q F (.eqRefl _) (coeff_mul_comm q F R S (mul d t) e pos hF)).eqTrans ?_
    refine (coeff_scale_two_of_red q F (mul e (mul d t)) pos (one_product q F R S _ _ pos)).eqSymm.eqTrans ?_
    exact (coeff_scalar_left q F R S two e (mul d t) pos).eqSymm
  have hdt2 : Γ ⊢[PRAAx] mul (mul d t) (mul d t) ≐ mul (mul d d) (mul t t) :=
    coeff_mul_pair_swap q F R S d t d t hq hF hR
  have he'2 : Γ ⊢[PRAAx] mul e' e' ≐
      coeffAdd q F e' (mul (mul d d) (coeffSub q F (mul t t) (coeffScale q F (two + two) unit))) := by
    refine (mul_add_vec q F R S e' e (mul d t) pos).eqTrans ?_
    refine (sum_congr q F (add_mul_vec q F R S e (mul d t) e pos)
      (add_mul_vec q F R S e (mul d t) (mul d t) pos)).eqTrans ?_
    refine (coeff_add_interchange q F (mul e e) (mul (mul d t) e) (mul e (mul d t))
      (mul (mul d t) (mul d t)) pos).eqTrans ?_
    refine (add_assoc_vec q F (mul e e) (mul e (mul d t))
      (coeffAdd q F (mul (mul d t) e) (mul (mul d t) (mul d t))) pos).eqTrans ?_
    refine (sum_congr q F (.eqRefl (mul e e))
      ((add_assoc_vec q F (mul e (mul d t)) (mul (mul d t) e)
        (mul (mul d t) (mul d t)) pos).eqSymm.eqTrans
        (sum_congr q F h_cross (.eqRefl _)))).eqTrans ?_
    refine (add_assoc_vec q F (mul e e) (mul (coeffScale q F two e) (mul d t))
      (mul (mul d t) (mul d t)) pos).eqSymm.eqTrans ?_
    refine (sum_congr q F h_mid hdt2).eqTrans ?_
    refine (add_assoc_vec q F e' _ (mul (mul d d) (mul t t)) pos).eqTrans ?_
    refine sum_congr q F (.eqRefl e') ?_
    refine (add_comm_vec q F _ (mul (mul d d) (mul t t))).eqTrans ?_
    exact (coeff_mul_sub_right q F R S (mul d d) (mul t t) (coeffScale q F (two + two) unit)
      pos hF).eqSymm
  exact (coeffSub_congr q F he'2 (.eqRefl e')).eqTrans
    ((coeffSub_congr q F (add_comm_vec q F e' _) (.eqRefl e')).eqTrans
      (coeff_add_sub_cancel_of_red q F _ e' pos (one_product q F R S _ _ pos) he'_red))

private def idemCertData (q F R S z e0 a0 : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT z (pairT e0 a0))
omit [Coefficients] in
ipra_subst idemCertData

private def idemCertStart : PTm 1 :=
  let s := sndT (var 0)
  let a0 := sndT (sndT s)
  let p := fstT (var 0)
  let qF := fstT p; let rs := sndT p
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  pairT a0 (pairT (coeffZero q F) (coeffUnit q F R S))

private def idemCertStep : PTm 3 :=
  let p := fstT (var 2)
  let qF := fstT p; let rs := sndT p
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  let r := sndT (var 2)
  let z := fstT r; let e0 := fstT (sndT r)
  let a := fstT (var 1); let c := fstT (sndT (var 1)); let zp := sndT (sndT (var 1))
  let es := idemIter q F R S e0 (var 0)
  let t := coeffSub q F (coeffUnit q F R S) (coeffScale q F two es)
  let mul := coeffMul q F R S
  let a' := mul (mul a a) (coeffSub q F (mul t t) (coeffScale q F (two + two) (coeffUnit q F R S)))
  let c' := coeffAdd q F c (mul zp (mul a t))
  let zp' := mul zp (mul z zp)
  pairT a' (pairT c' zp')

private def idemCert (q F R S z e0 a0 s : PTm n) :=
  ap2 (rec2 idemCertStart idemCertStep) s (idemCertData q F R S z e0 a0)
omit [Coefficients] in
ipra_subst idemCert [subst_ap2, subst_idemCertData]

/-- Quadratic error witness `a_s` in `(e_s^2 - e_s) = z^(2^s) · a_s`. -/
def idemWitA (q F R S z e0 a0 s : PTm n) := fstT (idemCert q F R S z e0 a0 s)
omit [Coefficients] in
ipra_subst idemWitA [subst_idemCert]

/-- Perturbation witness `c_s` in `e_s = e0 + z · c_s`. -/
def idemWitC (q F R S z e0 a0 s : PTm n) := fstT (sndT (idemCert q F R S z e0 a0 s))
omit [Coefficients] in
ipra_subst idemWitC [subst_idemCert]

/-- Companion witness `zp_s` satisfying `z · zp_s = z^(2^s)`. -/
def idemWitZp (q F R S z e0 a0 s : PTm n) := sndT (sndT (idemCert q F R S z e0 a0 s))
omit [Coefficients] in
ipra_subst idemWitZp [subst_idemCert]

private theorem idemCert_zero (q F R S z e0 a0 : PTm n) :
    Γ ⊢[PRAAx] idemCert q F R S z e0 a0 zero ≐
      pairT a0 (pairT (coeffZero q F) (coeffUnit q F R S)) := by
  refine (rec2_zero idemCertStart idemCertStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 idemCertStart (idemCertData q F R S z e0 a0) ≐ _
  ipra_eval [inst1, idemCertStart, idemCertData, subst_coeffZero, subst_coeffUnit]

private theorem idemCert_succ (q F R S z e0 a0 s : PTm n) :
    let es := idemIter q F R S e0 s
    let t := coeffSub q F (coeffUnit q F R S) (coeffScale q F two es)
    let a := idemWitA q F R S z e0 a0 s
    let c := idemWitC q F R S z e0 a0 s
    let zp := idemWitZp q F R S z e0 a0 s
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] idemCert q F R S z e0 a0 (succ s) ≐
      pairT (mul (mul a a) (coeffSub q F (mul t t) (coeffScale q F (two + two) (coeffUnit q F R S))))
        (pairT (coeffAdd q F c (mul zp (mul a t))) (mul zp (mul z zp))) := by
  refine (rec2_succ idemCertStart idemCertStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 idemCertStep s (idemCert q F R S z e0 a0 s)
    (idemCertData q F R S z e0 a0) ≐ _
  ipra_eval [idemCertStep, idemCertData, subst_idemIter, subst_coeffSub, subst_coeffUnit,
    subst_coeffScale, subst_coeffMul, subst_coeffAdd]

theorem idemWitA_zero (q F R S z e0 a0 : PTm n) :
    Γ ⊢[PRAAx] idemWitA q F R S z e0 a0 zero ≐ a0 :=
  (congrFst (idemCert_zero q F R S z e0 a0)).eqTrans (fst_pair _ _)

theorem idemWitC_zero (q F R S z e0 a0 : PTm n) :
    Γ ⊢[PRAAx] idemWitC q F R S z e0 a0 zero ≐ coeffZero q F :=
  (congrFst (congrSnd (idemCert_zero q F R S z e0 a0))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem idemWitZp_zero (q F R S z e0 a0 : PTm n) :
    Γ ⊢[PRAAx] idemWitZp q F R S z e0 a0 zero ≐ coeffUnit q F R S :=
  (congrSnd (congrSnd (idemCert_zero q F R S z e0 a0))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

theorem idemWitA_succ (q F R S z e0 a0 s : PTm n) :
    let es := idemIter q F R S e0 s
    let t := coeffSub q F (coeffUnit q F R S) (coeffScale q F two es)
    let a := idemWitA q F R S z e0 a0 s
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] idemWitA q F R S z e0 a0 (succ s) ≐
      mul (mul a a) (coeffSub q F (mul t t) (coeffScale q F (two + two) (coeffUnit q F R S))) :=
  (congrFst (idemCert_succ q F R S z e0 a0 s)).eqTrans (fst_pair _ _)

theorem idemWitC_succ (q F R S z e0 a0 s : PTm n) :
    let es := idemIter q F R S e0 s
    let t := coeffSub q F (coeffUnit q F R S) (coeffScale q F two es)
    let a := idemWitA q F R S z e0 a0 s
    let c := idemWitC q F R S z e0 a0 s
    let zp := idemWitZp q F R S z e0 a0 s
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] idemWitC q F R S z e0 a0 (succ s) ≐ coeffAdd q F c (mul zp (mul a t)) :=
  (congrFst (congrSnd (idemCert_succ q F R S z e0 a0 s))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem idemWitZp_succ (q F R S z e0 a0 s : PTm n) :
    let zp := idemWitZp q F R S z e0 a0 s
    Γ ⊢[PRAAx] idemWitZp q F R S z e0 a0 (succ s) ≐ coeffMul q F R S zp (coeffMul q F R S z zp) :=
  (congrSnd (congrSnd (idemCert_succ q F R S z e0 a0 s))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

/-- Quantifier-free quadratic invariant formula for idempotent Hensel lifting. -/
def idemInvFm (q F R S z e0 a0 s : PTm n) : Fm PTm n :=
  let es := idemIter q F R S e0 s
  let a := idemWitA q F R S z e0 a0 s
  let c := idemWitC q F R S z e0 a0 s
  let zp := idemWitZp q F R S z e0 a0 s
  let zk := coeffMul q F R S z zp
  coeffScale q F one es ≐ es ⋏
  coeffSub q F (coeffMul q F R S es es) es ≐ coeffMul q F R S zk a ⋏
  es ≐ coeffAdd q F e0 (coeffMul q F R S z c) ⋏
  zk ≐ coeffPower q F R S z (pw two s)

theorem subst_idemInvFm {m : ℕ} (σ : Fin n → PTm m) (q F R S z e0 a0 s : PTm n) :
    Fm.subst (idemInvFm q F R S z e0 a0 s) σ =
      idemInvFm (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ z) (Syn.subst σ e0) (Syn.subst σ a0) (Syn.subst σ s) := by
  simp only [idemInvFm, Fm.subst_and, Fm.subst_eq, subst_coeffScale, subst_idemIter,
    subst_idemWitA, subst_idemWitC, subst_idemWitZp, subst_coeffPower, subst_coeffMul,
    subst_coeffSub, subst_coeffAdd, pw, subst_ap2, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ]

theorem idemInvFm_QF (q F R S z e0 a0 s : PTm n) :
    (idemInvFm q F R S z e0 a0 s).QF := by
  simp [idemInvFm, Fm.QF]

variable [ModularCoefficients] [UnitalCoefficients]

/-- Quadratic invariant across all Hensel idempotent lifting steps `s`. -/
theorem idem_invariant (q F R S z e0 a0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (he0 : Γ ⊢[PRAAx] coeffScale q F one e0 ≐ e0)
    (hidem0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S e0 e0) e0 ≐ coeffMul q F R S z a0) :
    Γ ⊢[PRAAx] idemInvFm q F R S z e0 a0 s := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_idemInvFm, idemInvFm_QF]
  · refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
    · exact (scalar_right_congr q F one (idemIter_zero _ _ _ _ _)).eqTrans
        (he0.eqTrans (idemIter_zero _ _ _ _ _).eqSymm)
    · have hz0 : Γ ⊢[PRAAx] coeffMul q F R S z (idemWitZp q F R S z e0 a0 zero) ≐ z :=
        (mul_pair_congr q F R S (.eqRefl z) (idemWitZp_zero _ _ _ _ _ _ _)).eqTrans
          (coeff_mul_unit_of_red q F R S z hq hF hR hz)
      have hez := idemIter_zero (Γ := Γ) q F R S e0
      exact (coeffSub_congr q F (mul_pair_congr q F R S hez hez) hez).eqTrans
        (hidem0.eqTrans (mul_pair_congr q F R S hz0.eqSymm (idemWitA_zero _ _ _ _ _ _ _).eqSymm))
    · refine (idemIter_zero _ _ _ _ _).eqTrans ?_
      refine (coeff_add_zero_of_red q F e0 pos he0).eqSymm.eqTrans ?_
      exact sum_congr q F (.eqRefl e0)
        ((empty_product q F R S z).eqSymm.eqTrans
          (mul_pair_congr q F R S (.eqRefl z) (idemWitC_zero _ _ _ _ _ _ _).eqSymm))
    · exact (mul_pair_congr q F R S (.eqRefl z) (idemWitZp_zero _ _ _ _ _ _ _)).eqTrans
        ((coeff_mul_unit_of_red q F R S z hq hF hR hz).eqTrans
          ((coeff_power_one_of_red q F R S z hq hF hR hz).eqSymm.eqTrans
            (coeff_power_congr q F R S (.eqRefl z) (pw_zero two).eqSymm)))
  · ipra_step [ih] with [hq, hF, hR, pos] using [subst_idemInvFm, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, z, e0, a0]
    let mul := coeffMul q' F' R' S'
    let es := idemIter q' F' R' S' e0' k
    let a := idemWitA q' F' R' S' z' e0' a0' k
    let c := idemWitC q' F' R' S' z' e0' a0' k
    let zp := idemWitZp q' F' R' S' z' e0' a0' k
    let zk := mul z' zp
    let es1 := idemIter q' F' R' S' e0' (succ k)
    let a1 := idemWitA q' F' R' S' z' e0' a0' (succ k)
    let c1 := idemWitC q' F' R' S' z' e0' a0' (succ k)
    let zp1 := idemWitZp q' F' R' S' z' e0' a0' (succ k)
    let zk1 := mul z' zp1
    unfold idemInvFm at ih
    have hes_red := ih.andE₁
    have hdiff := ih.andE₂.andE₁
    have hec := ih.andE₂.andE₂.andE₁
    have hzp := ih.andE₂.andE₂.andE₂
    have he_step := idemIter_succ (Γ := Δ) q' F' R' S' e0' k
    have ha_step := idemWitA_succ (Γ := Δ) q' F' R' S' z' e0' a0' k
    have hc_step := idemWitC_succ (Γ := Δ) q' F' R' S' z' e0' a0' k
    have hzp_step := idemWitZp_succ (Γ := Δ) q' F' R' S' z' e0' a0' k
    have hzk1 : Δ ⊢[PRAAx] zk1 ≐ mul zk zk :=
      (mul_pair_congr q' F' R' S' (.eqRefl z') hzp_step).eqTrans
        (coeff_mul_assoc q' F' R' S' z' zp (mul z' zp) hq hF hR).eqSymm
    have hpow_step : Δ ⊢[PRAAx] zk1 ≐ coeffPower q' F' R' S' z' (pw two (succ k)) := by
      refine hzk1.eqTrans ((mul_pair_congr q' F' R' S' hzp hzp).eqTrans ?_)
      refine (coeff_power_add q' F' R' S' z' (pw two k) (pw two k) hq hF hR).eqSymm.eqTrans ?_
      have hexp : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two (succ k) :=
        (by ipra_ring : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two k * two).eqTrans (pw_succ two k).eqSymm
      exact coeff_power_congr q' F' R' S' (.eqRefl z') hexp
    have hes1_red : Δ ⊢[PRAAx] coeffScale q' F' one es1 ≐ es1 :=
      (scalar_right_congr q' F' one he_step).eqTrans
        ((idem_step_red q' F' R' S' es hq hes_red).eqTrans he_step.eqSymm)
    have hqstep := idem_step_quadratic q' F' R' S' es hq hF hR hes_red
    dsimp only at hqstep
    let d := coeffSub q' F' (mul es es) es
    let t := coeffSub q' F' (coeffUnit q' F' R' S') (coeffScale q' F' two es)
    let factor := coeffSub q' F' (mul t t) (coeffScale q' F' (two + two) (coeffUnit q' F' R' S'))
    have hdd : Δ ⊢[PRAAx] mul d d ≐ mul (mul zk zk) (mul a a) :=
      (mul_pair_congr q' F' R' S' hdiff hdiff).eqTrans
        (coeff_mul_pair_swap q' F' R' S' zk a zk a hq hF hR)
    have hdiff1 : Δ ⊢[PRAAx] coeffSub q' F' (mul es1 es1) es1 ≐ mul zk1 a1 := by
      refine (coeffSub_congr q' F' (mul_pair_congr q' F' R' S' he_step he_step) he_step).eqTrans ?_
      refine hqstep.eqTrans ((mul_pair_congr q' F' R' S' hdd (.eqRefl factor)).eqTrans ?_)
      refine (coeff_mul_assoc q' F' R' S' (mul zk zk) (mul a a) factor hq hF hR).eqTrans ?_
      exact mul_pair_congr q' F' R' S' hzk1.eqSymm ha_step.eqSymm
    have hec1 : Δ ⊢[PRAAx] es1 ≐ coeffAdd q' F' e0' (mul z' c1) := by
      refine he_step.eqTrans ?_
      unfold idemNext
      refine (sum_congr q' F' hec
        ((mul_pair_congr q' F' R' S' hdiff (.eqRefl t)).eqTrans
          (coeff_mul_assoc q' F' R' S' zk a t hq hF hR))).eqTrans ?_
      refine (add_assoc_vec q' F' e0' (mul z' c) (mul zk (mul a t)) pos).eqTrans ?_
      refine sum_congr q' F' (.eqRefl e0') ?_
      refine (sum_congr q' F' (.eqRefl _) (coeff_mul_assoc q' F' R' S' z' zp (mul a t) hq hF hR)).eqTrans ?_
      exact (mul_add_vec q' F' R' S' z' c (mul zp (mul a t)) pos).eqSymm.eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hc_step.eqSymm)
    exact .andI hes1_red (.andI hdiff1 (.andI hec1 hpow_step))

/-- Constructive characteristic-free Hensel idempotent lifting modulo any nilpotent ideal `(z)`
with `z^K = 0`. -/
theorem idem_hensel_lift (q F R S z K e0 a0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (he0 : Γ ⊢[PRAAx] coeffScale q F one e0 ≐ e0)
    (hidem0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S e0 e0) e0 ≐ coeffMul q F R S z a0) :
    let E := idemIter q F R S e0 K
    let C := idemWitC q F R S z e0 a0 K
    Γ ⊢[PRAAx] coeffScale q F one E ≐ E ⋏
      coeffMul q F R S E E ≐ E ⋏
      E ≐ coeffAdd q F e0 (coeffMul q F R S z C) := by
  intro E C
  have pos := le_trans Common.one_le_two hq
  have hinv := idem_invariant q F R S z e0 a0 K hq hF hR hz he0 hidem0
  unfold idemInvFm at hinv
  have hE_red := hinv.andE₁
  have hdiff := hinv.andE₂.andE₁
  have hEC := hinv.andE₂.andE₂.andE₁
  have hzk := hinv.andE₂.andE₂.andE₂
  have hzk0 : Γ ⊢[PRAAx] coeffMul q F R S z (idemWitZp q F R S z e0 a0 K) ≐ coeffZero q F :=
    hzk.eqTrans (coeff_power_zero_of_le q F R S z K (pw two K) hq hF hR hzK (le_pw_two K))
  have hSub0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S E E) E ≐ coeffZero q F :=
    hdiff.eqTrans ((mul_pair_congr q F R S hzk0 (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hIdem : Γ ⊢[PRAAx] coeffMul q F R S E E ≐ E :=
    coeff_eq_of_sub_zero_of_red q F (coeffMul q F R S E E) E pos (one_product q F R S E E pos)
      hE_red hSub0
  exact .andI hE_red (.andI hIdem hEC)

/-- Uniqueness of reduced idempotents congruent modulo a nilpotent ideal `(z)` with `z^K = 0`. -/
theorem idem_hensel_unique (q F R S z K e1 e2 c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (he1 : Γ ⊢[PRAAx] coeffScale q F one e1 ≐ e1)
    (he2 : Γ ⊢[PRAAx] coeffScale q F one e2 ≐ e2)
    (he1_idem : Γ ⊢[PRAAx] coeffMul q F R S e1 e1 ≐ e1)
    (he2_idem : Γ ⊢[PRAAx] coeffMul q F R S e2 e2 ≐ e2)
    (hdiff : Γ ⊢[PRAAx] coeffSub q F e1 e2 ≐ coeffMul q F R S z c) :
    Γ ⊢[PRAAx] e1 ≐ e2 := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let h := coeffSub q F e1 e2
  have hh_red : Γ ⊢[PRAAx] coeffScale q F one h ≐ h := coeff_sub_red q F e1 e2 pos he1
  have he12_red : Γ ⊢[PRAAx] coeffScale q F one (mul e1 e2) ≐ mul e1 e2 :=
    one_product q F R S e1 e2 pos
  have h12h : Γ ⊢[PRAAx] mul (mul e1 e2) h ≐ coeffZero q F := by
    refine (coeff_mul_sub_right q F R S (mul e1 e2) e1 e2 pos hF).eqTrans ?_
    have t1 : Γ ⊢[PRAAx] mul (mul e1 e2) e1 ≐ mul e1 e2 :=
      (coeff_mul_assoc q F R S e1 e2 e1 hq hF hR).eqTrans
        ((coeff_mul_assoc_swap12 q F R S e1 e2 e1 hq hF hR).eqTrans
          ((mul_pair_congr q F R S (.eqRefl e2) he1_idem).eqTrans
            (coeff_mul_comm q F R S e2 e1 pos hF)))
    have t2 : Γ ⊢[PRAAx] mul (mul e1 e2) e2 ≐ mul e1 e2 :=
      (coeff_mul_assoc q F R S e1 e2 e2 hq hF hR).eqTrans (mul_pair_congr q F R S (.eqRefl e1) he2_idem)
    exact (coeffSub_congr q F t1 t2).eqTrans (coeff_sub_self_of_red q F (mul e1 e2) pos he12_red)
  have he1h : Γ ⊢[PRAAx] mul (mul e1 h) h ≐ mul e1 h := by
    have h1 : Γ ⊢[PRAAx] mul e1 h ≐ coeffSub q F e1 (mul e1 e2) :=
      (coeff_mul_sub_right q F R S e1 e1 e2 pos hF).eqTrans
        (coeffSub_congr q F he1_idem (.eqRefl (mul e1 e2)))
    refine (mul_pair_congr q F R S h1 (.eqRefl h)).eqTrans ?_
    refine (coeff_mul_sub_left q F R S e1 (mul e1 e2) h pos).eqTrans ?_
    exact (coeffSub_congr q F (.eqRefl (mul e1 h)) h12h).eqTrans
      (coeff_sub_zero_of_red q F (mul e1 h) pos (one_product q F R S e1 h pos))
  have he2h : Γ ⊢[PRAAx] mul (mul e2 h) h ≐ coeffNeg q F (mul e2 h) := by
    have h2 : Γ ⊢[PRAAx] mul e2 h ≐ coeffSub q F (mul e1 e2) e2 :=
      (coeff_mul_sub_right q F R S e2 e1 e2 pos hF).eqTrans
        (coeffSub_congr q F (coeff_mul_comm q F R S e2 e1 pos hF) he2_idem)
    refine (mul_pair_congr q F R S h2 (.eqRefl h)).eqTrans ?_
    refine (coeff_mul_sub_left q F R S (mul e1 e2) e2 h pos).eqTrans ?_
    exact (coeffSub_congr q F h12h (.eqRefl (mul e2 h))).eqTrans
      (coeff_zero_sub_of_red q F (mul e2 h) pos)
  have hh3 : Γ ⊢[PRAAx] mul (mul h h) h ≐ h := by
    refine (coeff_mul_assoc q F R S h h h hq hF hR).eqTrans ?_
    refine (coeff_mul_sub_left q F R S e1 e2 (mul h h) pos).eqTrans ?_
    have p1 : Γ ⊢[PRAAx] mul e1 (mul h h) ≐ mul e1 h :=
      (coeff_mul_assoc q F R S e1 h h hq hF hR).eqSymm.eqTrans he1h
    have p2 : Γ ⊢[PRAAx] mul e2 (mul h h) ≐ coeffNeg q F (mul e2 h) :=
      (coeff_mul_assoc q F R S e2 h h hq hF hR).eqSymm.eqTrans he2h
    refine (coeffSub_congr q F p1 p2).eqTrans ?_
    refine (sum_congr q F (.eqRefl (mul e1 h))
      (coeff_neg_neg_of_red q F (mul e2 h) pos (one_product q F R S e2 h pos))).eqTrans ?_
    refine (add_mul_vec q F R S e1 e2 h pos).eqSymm.eqTrans ?_
    refine (coeff_sq_sub_sq q F R S e1 e2 hq hF).eqTrans ?_
    exact coeffSub_congr q F he1_idem he2_idem
  have hzcK : Γ ⊢[PRAAx] coeffPower q F R S (mul z c) K ≐ coeffZero q F :=
    (coeff_power_product q F R S z c K hq hF hR).eqTrans
      ((mul_pair_congr q F R S hzK (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hN_K : Γ ⊢[PRAAx] coeffPower q F R S (mul h h) K ≐ coeffZero q F :=
    (coeff_power_congr q F R S (mul_pair_congr q F R S hdiff hdiff) (.eqRefl K)).eqTrans
      ((coeff_power_product q F R S (mul z c) (mul z c) K hq hF hR).eqTrans
        ((mul_pair_congr q F R S hzcK (.eqRefl _)).eqTrans (empty_left_product q F R S _)))
  have h1N_h : Γ ⊢[PRAAx] mul (coeffSub q F (coeffUnit q F R S) (mul h h)) h ≐ coeffZero q F :=
    (coeff_mul_sub_left q F R S (coeffUnit q F R S) (mul h h) h pos).eqTrans
      ((coeffSub_congr q F (coeff_unit_mul_of_red q F R S h hq hF hR hh_red) hh3).eqTrans
        (coeff_sub_self_of_red q F h pos hh_red))
  exact coeff_eq_of_sub_zero_of_red q F e1 e2 pos he1 he2
    (nakayama_zero_of_mul_sub q F R S (mul h h) K h hq hF hR hh_red hN_K h1N_h)

omit [ModularCoefficients] in
/-- Any positive power of an idempotent equals itself. -/
theorem idem_power_eq (q F R S e k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hk : Γ ⊢[PRAAx] le one k)
    (he_red : Γ ⊢[PRAAx] coeffScale q F one e ≐ e)
    (he_idem : Γ ⊢[PRAAx] coeffMul q F R S e e ≐ e) :
    Γ ⊢[PRAAx] coeffPower q F R S e k ≐ e := by
  have hi : Γ ⊢[PRAAx] le one k ⟶ coeffPower q F R S e k ≐ e := by
    ipra_induct k using [subst_le, subst_coeffPower]
    · exact .impI (le_lt_absurd _ Prf.hyp0 (le_refl one))
    · ipra_step [ih] with [hq, hF, hR, he_red, he_idem] using [subst_le, subst_coeffPower, pw]
      ipra_scope m sh Δ shifting [q, F, R, S, e]
      refine .impI ?_
      have hm1 : (le one (succ m) :: Δ) ⊢[PRAAx] lt zero (succ m) := Prf.hyp0
      refine (lt_succ_cases hm1).orE ?_ ?_
      · have hlt : (lt zero m :: le one (succ m) :: Δ) ⊢[PRAAx] le one m := Prf.hyp0
        have hpm := ih.wk.wk.impE hlt
        exact (coeff_power_succ q' F' R' S' e' m).eqTrans
          ((mul_pair_congr q' F' R' S' hpm (.eqRefl e')).eqTrans he_idem.wk.wk)
      · have heq : (zero ≐ m) :: le one (succ m) :: Δ ⊢[PRAAx] m ≐ zero := Prf.hyp0.eqSymm
        exact (coeff_power_succ q' F' R' S' e' m).eqTrans
          ((mul_pair_congr q' F' R' S'
            ((coeff_power_congr q' F' R' S' (.eqRefl e') heq).eqTrans (coeff_power_zero _ _ _ _ _))
            (.eqRefl e')).eqTrans
            (coeff_unit_mul_of_red q' F' R' S' e' hq.wk.wk hF.wk.wk hR.wk.wk he_red.wk.wk))
  exact hi.impE hk

omit [ModularCoefficients] in
/-- Two idempotents whose product lies in a nilpotent ideal `(z)` (`z^K = 0`) are orthogonal. -/
theorem idem_orthogonal_of_nilpotent_prod (q F R S z K e1 e2 c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (he1_idem : Γ ⊢[PRAAx] coeffMul q F R S e1 e1 ≐ e1)
    (he2_idem : Γ ⊢[PRAAx] coeffMul q F R S e2 e2 ≐ e2)
    (hprod : Γ ⊢[PRAAx] coeffMul q F R S e1 e2 ≐ coeffMul q F R S z c) :
    Γ ⊢[PRAAx] coeffMul q F R S e1 e2 ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  let p := coeffMul q F R S e1 e2
  have hp_red : Γ ⊢[PRAAx] coeffScale q F one p ≐ p := one_product q F R S e1 e2 pos
  have hp_idem : Γ ⊢[PRAAx] coeffMul q F R S p p ≐ p :=
    (coeff_mul_pair_swap q F R S e1 e2 e1 e2 hq hF hR).eqTrans
      (mul_pair_congr q F R S he1_idem he2_idem)
  have h1s : Γ ⊢[PRAAx] le one (succ K) := Common.one_le_succ K
  have hpow_p : Γ ⊢[PRAAx] p ≐ coeffPower q F R S p (succ K) :=
    (idem_power_eq q F R S p (succ K) hq hF hR h1s hp_red hp_idem).eqSymm
  have hz_succ : Γ ⊢[PRAAx] coeffPower q F R S z (succ K) ≐ coeffZero q F :=
    (coeff_power_succ q F R S z K).eqTrans
      ((mul_pair_congr q F R S hzK (.eqRefl z)).eqTrans (empty_left_product q F R S z))
  exact hpow_p.eqTrans
    ((coeff_power_congr q F R S hprod (.eqRefl (succ K))).eqTrans
      ((coeff_power_product q F R S z c (succ K) hq hF hR).eqTrans
        ((mul_pair_congr q F R S hz_succ (.eqRefl _)).eqTrans (empty_left_product q F R S _))))

/-- Orthogonal complement `1 - e` of a reduced idempotent `e`. -/
theorem idem_complement (q F R S e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (he_red : Γ ⊢[PRAAx] coeffScale q F one e ≐ e)
    (he_idem : Γ ⊢[PRAAx] coeffMul q F R S e e ≐ e) :
    let e' := coeffSub q F (coeffUnit q F R S) e
    Γ ⊢[PRAAx] coeffScale q F one e' ≐ e' ⋏
      coeffMul q F R S e' e' ≐ e' ⋏
      coeffMul q F R S e e' ≐ coeffZero q F ⋏
      coeffAdd q F e e' ≐ coeffUnit q F R S := by
  intro e'
  have pos := le_trans Common.one_le_two hq
  have hu := coeff_unit_one q F R S hq hF hR
  have he'_red : Γ ⊢[PRAAx] coeffScale q F one e' ≐ e' := coeff_sub_red q F _ e pos hu
  have hOrth : Γ ⊢[PRAAx] coeffMul q F R S e e' ≐ coeffZero q F :=
    (coeff_mul_sub_right q F R S e (coeffUnit q F R S) e pos hF).eqTrans
      ((coeffSub_congr q F (coeff_mul_unit_of_red q F R S e hq hF hR he_red) he_idem).eqTrans
        (coeff_sub_self_of_red q F e pos he_red))
  have he'_idem : Γ ⊢[PRAAx] coeffMul q F R S e' e' ≐ e' := by
    refine (coeff_mul_sub_left q F R S (coeffUnit q F R S) e e' pos).eqTrans ?_
    refine (coeffSub_congr q F (coeff_unit_mul_of_red q F R S e' hq hF hR he'_red) hOrth).eqTrans ?_
    exact coeff_sub_zero_of_red q F e' pos he'_red
  have hSum : Γ ⊢[PRAAx] coeffAdd q F e e' ≐ coeffUnit q F R S :=
    (add_comm_vec q F e e').eqTrans (coeff_sub_add_cancel_of_red q F _ e pos hu he_red)
  exact .andI he'_red (.andI he'_idem (.andI hOrth hSum))

/-- Peirce decomposition `A = e · A + (1 - e) · A` for any reduced idempotent `e` and reduced `A`. -/
theorem idem_peirce_split (q F R S e A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (he_red : Γ ⊢[PRAAx] coeffScale q F one e ≐ e)
    (he_idem : Γ ⊢[PRAAx] coeffMul q F R S e e ≐ e)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    let e' := coeffSub q F (coeffUnit q F R S) e
    Γ ⊢[PRAAx] A ≐ coeffAdd q F (coeffMul q F R S e A) (coeffMul q F R S e' A) ⋏
      coeffMul q F R S e (coeffMul q F R S e A) ≐ coeffMul q F R S e A ⋏
      coeffMul q F R S e' (coeffMul q F R S e A) ≐ coeffZero q F := by
  intro e'
  have pos := le_trans Common.one_le_two hq
  have hc := idem_complement q F R S e hq hF hR he_red he_idem
  have hSplit : Γ ⊢[PRAAx] A ≐ coeffAdd q F (coeffMul q F R S e A) (coeffMul q F R S e' A) :=
    (coeff_unit_mul_of_red q F R S A hq hF hR hA).eqSymm.eqTrans
      ((mul_pair_congr q F R S hc.andE₂.andE₂.andE₂.eqSymm (.eqRefl A)).eqTrans
        (add_mul_vec q F R S e e' A pos))
  have hProj : Γ ⊢[PRAAx] coeffMul q F R S e (coeffMul q F R S e A) ≐ coeffMul q F R S e A :=
    (coeff_mul_assoc q F R S e e A hq hF hR).eqSymm.eqTrans (mul_pair_congr q F R S he_idem (.eqRefl A))
  have hCompZero : Γ ⊢[PRAAx] coeffMul q F R S e' (coeffMul q F R S e A) ≐ coeffZero q F :=
    (coeff_mul_assoc q F R S e' e A hq hF hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S ((coeff_mul_comm q F R S e' e pos hF).eqTrans hc.andE₂.andE₂.andE₁)
        (.eqRefl A)).eqTrans (empty_left_product q F R S A))
  exact .andI hSplit (.andI hProj hCompZero)

omit [ModularCoefficients] [UnitalCoefficients] in
/-- Sum of two orthogonal reduced idempotents is a reduced idempotent. -/
theorem idem_sum_orthogonal (q F R S e1 e2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (he1_red : Γ ⊢[PRAAx] coeffScale q F one e1 ≐ e1)
    (he2_red : Γ ⊢[PRAAx] coeffScale q F one e2 ≐ e2)
    (he1_idem : Γ ⊢[PRAAx] coeffMul q F R S e1 e1 ≐ e1)
    (he2_idem : Γ ⊢[PRAAx] coeffMul q F R S e2 e2 ≐ e2)
    (horth : Γ ⊢[PRAAx] coeffMul q F R S e1 e2 ≐ coeffZero q F) :
    let e := coeffAdd q F e1 e2
    Γ ⊢[PRAAx] coeffScale q F one e ≐ e ⋏ coeffMul q F R S e e ≐ e := by
  intro e
  have pos := le_trans Common.one_le_two hq
  have hred : Γ ⊢[PRAAx] coeffScale q F one e ≐ e := coeff_scale_one_add q F e1 e2 pos he1_red he2_red
  have horth21 : Γ ⊢[PRAAx] coeffMul q F R S e2 e1 ≐ coeffZero q F :=
    (coeff_mul_comm q F R S e2 e1 pos hF).eqTrans horth
  have hidem : Γ ⊢[PRAAx] coeffMul q F R S e e ≐ e := by
    refine (mul_add_vec q F R S e e1 e2 pos).eqTrans ?_
    exact sum_congr q F
      ((add_mul_vec q F R S e1 e2 e1 pos).eqTrans
        ((sum_congr q F he1_idem horth21).eqTrans (coeff_add_zero_of_red q F e1 pos he1_red)))
      ((add_mul_vec q F R S e1 e2 e2 pos).eqTrans
        ((sum_congr q F horth he2_idem).eqTrans (coeff_zero_add_of_red q F e2 pos he2_red)))
  exact .andI hred hidem

private def orthRowFm (q F R S E i : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (entry (Syn.shift E) (var 0)) (entry (Syn.shift E) (Syn.shift i)) ≐
    coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst orthRowFm [Fm.subst_all, Fm.subst_imp, subst_lt, subst_coeffMul, subst_entry,
  subst_coeffZero, Syn.subst_shift, Syn.shift_subst]

private def orthFm (q F R S E r : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    orthRowFm (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift E) (var 0))
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst orthFm [Fm.subst_all, Fm.subst_imp, subst_lt, subst_orthRowFm,
  Syn.subst_shift, Syn.shift_subst]

omit [ModularCoefficients] [UnitalCoefficients] in
private theorem idem_prefix_orth (q F R S r E m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] lt m r)
    (hOrth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E)) (var 0)) (entry (Syn.shift (Syn.shift E)) (var 1)) ≐
        coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))))) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffSum jetEntry q F m E) (entry E m) ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  change Γ ⊢[PRAAx] orthFm q F R S E r at hOrth
  have hRow : Γ ⊢[PRAAx] orthRowFm q F R S E m := by
    ipra_elim hOrth at m with [hm] using [orthFm, subst_orthRowFm]
  refine (coeff_mul_comm q F R S (coeffSum jetEntry q F m E) (entry E m) pos hF).eqTrans ?_
  refine (fold_product jetEntry jetEntry q F R S (entry E m) m E
      (jetAct q F R S m (entry E m) E) pos ?_).eqTrans ?_
  · ipra_enter [hj] using [subst_jetAct]
    ipra_scope j sh Δ shifting [q, F, R, S, m, E]
    exact (mul_pair_congr q' F' R' S' (.eqRefl _) (jet_entry E' j)).eqTrans
      ((jet_act_at q' F' R' S' m' (entry E' m') E' j hj).eqSymm.eqTrans (jet_entry _ j).eqSymm)
  · refine fold_zero jetEntry q F m (jetAct q F R S m (entry E m) E) ?_
    ipra_enter [hj] with [pos, hF, hRow] using [subst_jetAct, subst_orthRowFm]
    ipra_scope j sh Δ shifting [q, F, R, S, m, E]
    have hji : Δ ⊢[PRAAx] coeffMul q' F' R' S' (entry E' j) (entry E' m') ≐ coeffZero q' F' := by
      ipra_elim hRow at j with [hj] using
        [q', F', R', S', m', E', j, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         orthRowFm, subst_coeffMul, subst_entry, subst_coeffZero]
    exact (jet_entry (jetAct q' F' R' S' m' (entry E' m') E') j).eqTrans
      ((jet_act_at q' F' R' S' m' (entry E' m') E' j hj).eqTrans
        ((coeff_mul_comm q' F' R' S' (entry E' m') (entry E' j) pos hF).eqTrans hji))

omit [ModularCoefficients] [UnitalCoefficients] in
private theorem idem_prefix_tail_orth (q F R S r E m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hmi : Γ ⊢[PRAAx] le m i) (hi : Γ ⊢[PRAAx] lt i r)
    (hOrth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E)) (var 0)) (entry (Syn.shift (Syn.shift E)) (var 1)) ≐
        coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))))) :
    Γ ⊢[PRAAx] coeffMul q F R S (entry E i) (coeffSum jetEntry q F m E) ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  change Γ ⊢[PRAAx] orthFm q F R S E r at hOrth
  have hRow : Γ ⊢[PRAAx] orthRowFm q F R S E i := by
    ipra_elim hOrth at i with [hi] using [orthFm, subst_orthRowFm]
  refine (fold_product jetEntry jetEntry q F R S (entry E i) m E
      (jetAct q F R S m (entry E i) E) pos ?_).eqTrans ?_
  · ipra_enter [hj] using [subst_jetAct]
    ipra_scope j sh Δ shifting [q, F, R, S, m, E, i]
    exact (mul_pair_congr q' F' R' S' (.eqRefl _) (jet_entry E' j)).eqTrans
      ((jet_act_at q' F' R' S' m' (entry E' i') E' j hj).eqSymm.eqTrans (jet_entry _ j).eqSymm)
  · refine fold_zero jetEntry q F m (jetAct q F R S m (entry E i) E) ?_
    ipra_enter [hj] with [pos, hF, hRow, hmi] using [subst_jetAct, subst_orthRowFm]
    ipra_scope j sh Δ shifting [q, F, R, S, m, E, i]
    have hji : Δ ⊢[PRAAx] coeffMul q' F' R' S' (entry E' j) (entry E' i') ≐ coeffZero q' F' := by
      ipra_elim hRow at j with [lt_of_lt_of_le hj hmi] using
        [q', F', R', S', E', i', j, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         orthRowFm, subst_coeffMul, subst_entry, subst_coeffZero]
    exact (jet_entry (jetAct q' F' R' S' m' (entry E' i') E') j).eqTrans
      ((jet_act_at q' F' R' S' m' (entry E' i') E' j hj).eqTrans
        ((coeff_mul_comm q' F' R' S' (entry E' i') (entry E' j) pos hF).eqTrans hji))

omit [ModularCoefficients] [UnitalCoefficients] in
/-- A finite pairwise-orthogonal family `E` (`0 ≤ i < r`) of reduced idempotents sums to a
reduced idempotent `S`, and `E_i · S = E_i` for every `i < r`. -/
theorem idem_finite_sum_idem (q F R S r E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hRed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E) (var 0)) ≐
        entry (Syn.shift E) (var 0)))
    (hIdem : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift E) (var 0)) (entry (Syn.shift E) (var 0)) ≐
      entry (Syn.shift E) (var 0)))
    (hOrth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E)) (var 0)) (entry (Syn.shift (Syn.shift E)) (var 1)) ≐
        coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))))) :
    let sumE := coeffSum jetEntry q F r E
    Γ ⊢[PRAAx] coeffScale q F one sumE ≐ sumE ⋏
      coeffMul q F R S sumE sumE ≐ sumE ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (entry (Syn.shift E) (var 0)) (Syn.shift sumE) ≐
        entry (Syn.shift E) (var 0)) := by
  intro sumE
  have pos := le_trans Common.one_le_two hq
  have hSumPrefix : Γ ⊢[PRAAx]
      coeffScale q F one (coeffSum jetEntry q F r E) ≐ coeffSum jetEntry q F r E ⋏
      coeffMul q F R S (coeffSum jetEntry q F r E) (coeffSum jetEntry q F r E) ≐
        coeffSum jetEntry q F r E := by
    ipra_induct_upto r using [subst_coeffScale, subst_coeffSum, subst_coeffMul]
    · ipra_rw [coeff_sum_zero] using [subst_coeffScale, subst_coeffMul]
      exact .andI (scalar_zero_vec q F one) (empty_product q F R S _)
    · ipra_step [ih, hi] with [hq, hF, hRed, hIdem, hOrth] using
        [subst_coeffScale, subst_coeffSum, subst_coeffMul, subst_entry]
      ipra_scope m sh Δ shifting [q, F, R, S, r, E]
      have hm_red : Δ ⊢[PRAAx] coeffScale q' F' one (entry E' m) ≐ entry E' m := by
        ipra_elim hRed at m with [hi] using
          [q', F', r', E', m, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
           subst_coeffScale, subst_entry]
      have hm_idem : Δ ⊢[PRAAx] coeffMul q' F' R' S' (entry E' m) (entry E' m) ≐ entry E' m := by
        ipra_elim hIdem at m with [hi] using
          [q', F', R', S', r', E', m, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
           subst_coeffMul, subst_entry]
      have hOrth' : Δ ⊢[PRAAx] orthFm q' F' R' S' E' r' := by
        simpa [orthFm, orthRowFm, q', F', R', S', E', r', Syn.shift, subst_up_shift_raw] using hOrth
      have hm_orth : Δ ⊢[PRAAx] coeffMul q' F' R' S' (coeffSum jetEntry q' F' m E') (entry E' m) ≐
          coeffZero q' F' :=
        idem_prefix_orth q' F' R' S' r' E' m hq hF hi hOrth'
      have hsucc := idem_sum_orthogonal q' F' R' S' (coeffSum jetEntry q' F' m E') (entry E' m)
        hq hF ih.andE₁ hm_red ih.andE₂ hm_idem hm_orth
      have hEq : Δ ⊢[PRAAx] coeffSum jetEntry q' F' (succ m) E' ≐
          coeffAdd q' F' (coeffSum jetEntry q' F' m E') (entry E' m) :=
        (coeff_sum_succ jetEntry q' F' m E').eqTrans (sum_congr q' F' (.eqRefl _) (jet_entry E' m))
      exact .andI
        ((scalar_right_congr q' F' one hEq).eqTrans (hsucc.andE₁.eqTrans hEq.eqSymm))
        ((mul_pair_congr q' F' R' S' hEq hEq).eqTrans (hsucc.andE₂.eqTrans hEq.eqSymm))
  have hProj : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift E) (var 0)) (Syn.shift sumE) ≐
      entry (Syn.shift E) (var 0)) := by
    dsimp only [sumE]
    ipra_enter [hi] with [hq, hF, hRed, hIdem, hOrth] using
      [subst_coeffMul, subst_entry, subst_coeffSum]
    ipra_scope i sh Δ shifting [q, F, R, S, r, E]
    have hProjPrefix : Δ ⊢[PRAAx] lt i r' ⟶
        coeffMul q' F' R' S' (entry E' i) (coeffSum jetEntry q' F' r' E') ≐ entry E' i := by
      ipra_induct_upto r' using [subst_lt, subst_coeffMul, subst_entry, subst_coeffSum]
      · exact .impI (lt_zero_absurd _ Prf.hyp0)
      · ipra_step [ih, hm] with [hq, hF, hRed, hIdem, hOrth] using
          [subst_lt, subst_coeffMul, subst_entry, subst_coeffSum]
        ipra_scope k sh2 Δ2 shifting
          [q1 := q', F1 := F', R1 := R', S1 := S', r1 := r', E1 := E', i1 := i]
        have hq1 : Δ2 ⊢[PRAAx] le two q1 := by
          simpa [Δ2, Δ, q1, q', Syn.shift, Fm.shift] using hq
        have hF1 : Δ2 ⊢[PRAAx] le one F1 := by
          simpa [Δ2, Δ, F1, F', Syn.shift, Fm.shift] using hF
        have hRed1 : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r1) ⟶
            coeffScale (Syn.shift q1) (Syn.shift F1) one (entry (Syn.shift E1) (var 0)) ≐
              entry (Syn.shift E1) (var 0)) := by
          simpa [Δ2, Δ, q1, F1, r1, E1, q', F', r', E',
            Syn.shift, Fm.shift, subst_up_shift_raw] using hRed
        have hIdem1 : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r1) ⟶
            coeffMul (Syn.shift q1) (Syn.shift F1) (Syn.shift R1) (Syn.shift S1)
              (entry (Syn.shift E1) (var 0)) (entry (Syn.shift E1) (var 0)) ≐
              entry (Syn.shift E1) (var 0)) := by
          simpa [Δ2, Δ, q1, F1, R1, S1, r1, E1, q', F', R', S', r', E',
            Syn.shift, Fm.shift, subst_up_shift_raw] using hIdem
        have hO1 : Δ2 ⊢[PRAAx] orthFm q1 F1 R1 S1 E1 r1 := by
          simpa [orthFm, orthRowFm, Δ2, Δ, q1, F1, R1, S1, E1, r1, q', F', R', S', E', r',
            Syn.shift, Fm.shift, subst_up_shift_raw] using hOrth
        refine .impI ?_
        have hlt_sk : (lt i1 (succ k) :: Δ2) ⊢[PRAAx] lt i1 (succ k) := Prf.hyp0
        have pos1 : (lt i1 (succ k) :: Δ2) ⊢[PRAAx] le one q1 := le_trans Common.one_le_two hq1.wk
        have hStepEq : (lt i1 (succ k) :: Δ2) ⊢[PRAAx] coeffMul q1 F1 R1 S1 (entry E1 i1)
              (coeffSum jetEntry q1 F1 (succ k) E1) ≐
            coeffAdd q1 F1
              (coeffMul q1 F1 R1 S1 (entry E1 i1) (coeffSum jetEntry q1 F1 k E1))
              (coeffMul q1 F1 R1 S1 (entry E1 i1) (entry E1 k)) :=
          (mul_pair_congr q1 F1 R1 S1 (.eqRefl _)
            ((coeff_sum_succ jetEntry q1 F1 k E1).eqTrans
              (sum_congr q1 F1 (.eqRefl _) (jet_entry E1 k)))).eqTrans
            (mul_add_vec q1 F1 R1 S1 _ _ _ pos1)
        refine hStepEq.eqTrans ?_
        refine (lt_succ_cases hlt_sk).orE ?_ ?_
        · let Δlt := lt i1 k :: lt i1 (succ k) :: Δ2
          have hlt_ik : Δlt ⊢[PRAAx] lt i1 k := Prf.hyp0
          have hi_r : Δlt ⊢[PRAAx] lt i1 r1 := lt_of_lt_of_le hlt_ik (le_of_lt hm.wk.wk)
          have hIH := ih.wk.wk.impE hlt_ik
          have hOr : Δlt ⊢[PRAAx] orthRowFm q1 F1 R1 S1 E1 k := by
            ipra_elim hO1.wk.wk at k with [hm.wk.wk] using
              [k, r1, r', Syn.shift, subst_inst_shift_raw, orthFm, subst_orthRowFm]
          have hk_orth : Δlt ⊢[PRAAx] coeffMul q1 F1 R1 S1 (entry E1 i1) (entry E1 k) ≐
              coeffZero q1 F1 := by
            ipra_elim hOr at i1 with [hlt_ik] using
              [i1, i, Syn.shift, subst_inst_shift_raw, orthRowFm, subst_coeffMul, subst_entry, subst_coeffZero]
          have hi_red : Δlt ⊢[PRAAx] coeffScale q1 F1 one (entry E1 i1) ≐ entry E1 i1 := by
            ipra_elim hRed1.wk.wk at i1 with [hi_r] using
              [q1, F1, r1, E1, i1, q', F', r', E', i,
               Syn.shift, subst_up_shift_raw, subst_inst_shift_raw, subst_coeffScale, subst_entry]
          exact (sum_congr q1 F1 hIH hk_orth).eqTrans
            (coeff_add_zero_of_red q1 F1 (entry E1 i1) (le_trans Common.one_le_two hq1.wk.wk) hi_red)
        · let Δeq := (i1 ≐ k) :: lt i1 (succ k) :: Δ2
          have heq_ik : Δeq ⊢[PRAAx] i1 ≐ k := Prf.hyp0
          have hi_r : Δeq ⊢[PRAAx] lt i1 r1 := lt_congr heq_ik.eqSymm (.eqRefl r1) hm.wk.wk
          have hPre0 := idem_prefix_tail_orth q1 F1 R1 S1 r1 E1 k i1 hq1.wk.wk hF1.wk.wk
            (le_congr (.eqRefl k) heq_ik.eqSymm (le_refl k)) hi_r hO1.wk.wk
          have hi_idem : Δeq ⊢[PRAAx] coeffMul q1 F1 R1 S1 (entry E1 i1) (entry E1 i1) ≐
              entry E1 i1 := by
            ipra_elim hIdem1.wk.wk at i1 with [hi_r] using
              [q1, F1, R1, S1, r1, E1, i1, q', F', R', S', r', E', i,
               Syn.shift, subst_up_shift_raw, subst_inst_shift_raw, subst_coeffMul, subst_entry]
          have hi_red : Δeq ⊢[PRAAx] coeffScale q1 F1 one (entry E1 i1) ≐ entry E1 i1 := by
            ipra_elim hRed1.wk.wk at i1 with [hi_r] using
              [q1, F1, r1, E1, i1, q', F', r', E', i,
               Syn.shift, subst_up_shift_raw, subst_inst_shift_raw, subst_coeffScale, subst_entry]
          have hTail : Δeq ⊢[PRAAx] coeffMul q1 F1 R1 S1 (entry E1 i1) (entry E1 k) ≐
              entry E1 i1 :=
            (mul_pair_congr q1 F1 R1 S1 (.eqRefl _) (entry_congr (.eqRefl E1) heq_ik.eqSymm)).eqTrans
              hi_idem
          exact (sum_congr q1 F1 hPre0 hTail).eqTrans
            (coeff_zero_add_of_red q1 F1 (entry E1 i1) (le_trans Common.one_le_two hq1.wk.wk) hi_red)
    exact hProjPrefix.impE hi
  exact .andI hSumPrefix.andE₁ (.andI hSumPrefix.andE₂ hProj)

/-- If the sum `S` of a finite orthogonal idempotent family satisfies `1 - S = z · c` with
`z^K = 0`, then `S = 1` and any reduced element `A` decomposes as `A = ∑_{i<r} A · E_i`. -/
theorem idem_finite_sum_complete (q F R S z K r E c A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hRed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E) (var 0)) ≐
        entry (Syn.shift E) (var 0)))
    (hIdem : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift E) (var 0)) (entry (Syn.shift E) (var 0)) ≐
      entry (Syn.shift E) (var 0)))
    (hOrth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E)) (var 0)) (entry (Syn.shift (Syn.shift E)) (var 1)) ≐
        coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F)))))
    (hSumDiff : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffSum jetEntry q F r E) ≐
      coeffMul q F R S z c)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    let sumE := coeffSum jetEntry q F r E
    Γ ⊢[PRAAx] sumE ≐ coeffUnit q F R S ⋏
      A ≐ coeffSum jetEntry q F r (jetAct q F R S r A E) := by
  intro sumE
  have pos := le_trans Common.one_le_two hq
  have hS := idem_finite_sum_idem q F R S r E hq hF hRed hIdem hOrth
  have hu := coeff_unit_one q F R S hq hF hR
  have hu_idem := unit_square q F R S hq hF hR
  have hSumOne : Γ ⊢[PRAAx] sumE ≐ coeffUnit q F R S :=
    (idem_hensel_unique q F R S z K (coeffUnit q F R S) sumE c hq hF hR hzK hu hS.andE₁
      hu_idem hS.andE₂.andE₁ hSumDiff).eqSymm
  have hDecomp : Γ ⊢[PRAAx] A ≐ coeffSum jetEntry q F r (jetAct q F R S r A E) := by
    refine (coeff_mul_unit_of_red q F R S A hq hF hR hA).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S (.eqRefl A) hSumOne.eqSymm).eqTrans ?_
    refine fold_product jetEntry jetEntry q F R S A r E (jetAct q F R S r A E) pos ?_
    ipra_enter [hi] using [subst_jetAct]
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _)).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ (var 0) hi).eqSymm.eqTrans (jet_entry _ _).eqSymm)
  exact .andI hSumOne hDecomp

private def idemLiftBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let x := sndT (var 1)
  idemIter (fstT a) (sndT a) (fstT b) (sndT b) (entry (sndT x) (var 0)) (fstT x)

private def idemLiftData (q F R S K E0 : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT K E0)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst idemLiftData

/-- Coordinatewise Hensel lifting of a length-`r` family `E0` of approximate idempotents. -/
def idemLiftTable (q F R S K r E0 : PTm n) :=
  sequence idemLiftBody r (idemLiftData q F R S K E0)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst idemLiftTable [subst_sequence, subst_idemLiftData]

omit [ModularCoefficients] [UnitalCoefficients] in
/-- Each entry `i < r` of `idemLiftTable` is the `K`-step Hensel iterate of `entry E0 i`. -/
theorem idemLiftTable_at (q F R S K r E0 i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (idemLiftTable q F R S K r E0) i ≐
      idemIter q F R S (entry E0 i) K := by
  refine (sequence_decode idemLiftBody hi).eqTrans ?_
  ipra_eval [idemLiftBody, idemLiftData, subst_idemIter, subst_entry]

private def idemLiftWitBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  idemWitC (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (entry (fstT d) (var 0)) (entry (sndT d) (var 0)) (sndT c)

private def idemLiftWitData (q F R S z K E0 A0 : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT z K) (pairT E0 A0))
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst idemLiftWitData

/-- Sum of perturbation witnesses `c_i` across `0 ≤ i < r` in `idemLiftTable`. -/
def idemLiftWitSum (q F R S z K r E0 A0 : PTm n) :=
  coeffSum idemLiftWitBody q F r (idemLiftWitData q F R S z K E0 A0)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst idemLiftWitSum [subst_coeffSum, subst_idemLiftWitData]

omit [ModularCoefficients] [UnitalCoefficients] in
private theorem idemLiftWitBody_at (q F R S z K E0 A0 i : PTm n) :
    Γ ⊢[PRAAx] inst2 idemLiftWitBody i (idemLiftWitData q F R S z K E0 A0) ≐
      idemWitC q F R S z (entry E0 i) (entry A0 i) K := by
  ipra_eval [idemLiftWitBody, idemLiftWitData, subst_idemWitC, subst_entry]

omit [ModularCoefficients] [UnitalCoefficients] in
private theorem coeff_sum_jet_reduced (q F r E : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hRed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E) (var 0)) ≐
        entry (Syn.shift E) (var 0))) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffSum jetEntry q F r E) ≐ coeffSum jetEntry q F r E := by
  refine coeff_sum_reduced_of_terms jetEntry q F r E hq ?_
  ipra_enter [hi]
  ipra_scope i sh Δ shifting [q, F, r, E]
  have hEntry : Δ ⊢[PRAAx] coeffScale q' F' one (entry E' i) ≐ entry E' i :=
    hRed.allOpen.wk.impE hi
  exact (scalar_right_congr q' F' one (jet_entry E' i)).eqTrans
    (hEntry.eqTrans (jet_entry E' i).eqSymm)

omit [ModularCoefficients] [UnitalCoefficients] in
private theorem idem_lift_sum_prefix (q F R S z K r E0 A0 E m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le m r)
    (hCong : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      entry (Syn.shift E) (var 0) ≐
        coeffAdd (Syn.shift q) (Syn.shift F) (entry (Syn.shift E0) (var 0))
          (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
            (Syn.shift z)
            (idemWitC (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
              (Syn.shift z) (entry (Syn.shift E0) (var 0)) (entry (Syn.shift A0) (var 0))
              (Syn.shift K))))) :
    Γ ⊢[PRAAx] coeffSum jetEntry q F m E ≐
      coeffAdd q F (coeffSum jetEntry q F m E0)
        (coeffMul q F R S z (idemLiftWitSum q F R S z K m E0 A0)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct_upto m using
    [subst_coeffSum, subst_coeffAdd, subst_coeffMul, subst_idemLiftWitSum]
  · unfold idemLiftWitSum
    exact (coeff_sum_zero jetEntry q F E).eqTrans
      ((empty_add_empty q F).eqSymm.eqTrans
        (sum_congr q F (coeff_sum_zero jetEntry q F E0).eqSymm
          ((empty_product q F R S z).eqSymm.eqTrans
            (mul_pair_congr q F R S (.eqRefl z) (coeff_sum_zero idemLiftWitBody q F _).eqSymm))))
  · ipra_step [ih, hk] with [hq, pos, hm, hCong] using
      [subst_coeffSum, subst_coeffAdd, subst_coeffMul, subst_idemLiftWitSum]
    ipra_scope k sh Δ shifting [q, F, R, S, z, K, r, E0, A0, E]
    have hk_r : Δ ⊢[PRAAx] lt k r' := lt_of_lt_of_le hk hm
    have hCk : Δ ⊢[PRAAx] entry E' k ≐
        coeffAdd q' F' (entry E0' k)
          (coeffMul q' F' R' S' z' (idemWitC q' F' R' S' z' (entry E0' k) (entry A0' k) K')) := by
      ipra_elim hCong at k with [hk_r] using
        [q', F', R', S', z', K', r', E0', A0', E', k,
         Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_entry, subst_coeffAdd, subst_coeffMul, subst_idemWitC]
    have hLHS : Δ ⊢[PRAAx] coeffSum jetEntry q' F' (succ k) E' ≐
        coeffAdd q' F' (coeffSum jetEntry q' F' k E') (entry E' k) :=
      (coeff_sum_succ jetEntry q' F' k E').eqTrans (sum_congr q' F' (.eqRefl _) (jet_entry E' k))
    have hRHS0 : Δ ⊢[PRAAx] coeffSum jetEntry q' F' (succ k) E0' ≐
        coeffAdd q' F' (coeffSum jetEntry q' F' k E0') (entry E0' k) :=
      (coeff_sum_succ jetEntry q' F' k E0').eqTrans (sum_congr q' F' (.eqRefl _) (jet_entry E0' k))
    have hRHSw : Δ ⊢[PRAAx] idemLiftWitSum q' F' R' S' z' K' (succ k) E0' A0' ≐
        coeffAdd q' F' (idemLiftWitSum q' F' R' S' z' K' k E0' A0')
          (idemWitC q' F' R' S' z' (entry E0' k) (entry A0' k) K') :=
      (coeff_sum_succ idemLiftWitBody q' F' k _).eqTrans
        (sum_congr q' F' (.eqRefl _) (idemLiftWitBody_at q' F' R' S' z' K' E0' A0' k))
    refine hLHS.eqTrans ((sum_congr q' F' ih hCk).eqTrans ?_)
    refine (coeff_add_interchange q' F' (coeffSum jetEntry q' F' k E0')
      (coeffMul q' F' R' S' z' (idemLiftWitSum q' F' R' S' z' K' k E0' A0'))
      (entry E0' k) _ pos).eqTrans ?_
    exact sum_congr q' F' hRHS0.eqSymm
      ((mul_add_vec q' F' R' S' z' _ _ pos).eqSymm.eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hRHSw.eqSymm))

/-- Simultaneous Hensel lifting of a finite approximate complete orthogonal idempotent family `E0`
(`0 ≤ i < r`) modulo a nilpotent ideal `(z)` with `z^K = 0`. -/
theorem idem_lift_family (q F R S z K r E0 A0 B0 c0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hRed0 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E0) (var 0)) ≐
        entry (Syn.shift E0) (var 0)))
    (hIdem0 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffSub (Syn.shift q) (Syn.shift F)
        (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (entry (Syn.shift E0) (var 0)) (entry (Syn.shift E0) (var 0)))
        (entry (Syn.shift E0) (var 0)) ≐
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift z) (entry (Syn.shift A0) (var 0))))
    (hOrth0 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E0)) (var 0)) (entry (Syn.shift (Syn.shift E0)) (var 1)) ≐
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (Syn.shift (Syn.shift z)) (entry (Syn.shift (Syn.shift B0)) (pairT (var 0) (var 1))))))
    (hSum0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffSum jetEntry q F r E0) ≐
      coeffMul q F R S z c0) :
    let E := idemLiftTable q F R S K r E0
    Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E) (var 0)) ≐
          entry (Syn.shift E) (var 0)) ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (entry (Syn.shift E) (var 0)) (entry (Syn.shift E) (var 0)) ≐
        entry (Syn.shift E) (var 0)) ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        Fm.all (lt (var 0) (var 1) ⟶
          coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
            (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
            (entry (Syn.shift (Syn.shift E)) (var 0)) (entry (Syn.shift (Syn.shift E)) (var 1)) ≐
          coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F)))) ⋏
      coeffSum jetEntry q F r E ≐ coeffUnit q F R S ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        entry (Syn.shift E) (var 0) ≐
          coeffAdd (Syn.shift q) (Syn.shift F) (entry (Syn.shift E0) (var 0))
            (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
              (Syn.shift z)
              (idemWitC (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
                (Syn.shift z) (entry (Syn.shift E0) (var 0)) (entry (Syn.shift A0) (var 0))
                (Syn.shift K)))) := by
  intro E
  have pos := le_trans Common.one_le_two hq
  have hRed : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E) (var 0)) ≐
        entry (Syn.shift E) (var 0)) := by
    dsimp only [E]
    ipra_enter [hi] with [hq, hF, hR, hz, hzK, hRed0, hIdem0] using
      [subst_coeffScale, subst_entry, subst_idemLiftTable]
    ipra_scope i sh Δ shifting [q, F, R, S, z, K, r, E0, A0]
    have hR0 : Δ ⊢[PRAAx] coeffScale q' F' one (entry E0' i) ≐ entry E0' i := by
      ipra_elim hRed0 at i with [hi] using
        [q', F', r', E0', i, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffScale, subst_entry]
    have hI0 : Δ ⊢[PRAAx] coeffSub q' F' (coeffMul q' F' R' S' (entry E0' i) (entry E0' i))
        (entry E0' i) ≐ coeffMul q' F' R' S' z' (entry A0' i) := by
      ipra_elim hIdem0 at i with [hi] using
        [q', F', R', S', z', r', E0', A0', i, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffSub, subst_coeffMul, subst_entry]
    have hL := idem_hensel_lift q' F' R' S' z' K' (entry E0' i) (entry A0' i) hq hF hR hz hzK hR0 hI0
    have hE := idemLiftTable_at (Γ := Δ) q' F' R' S' K' r' E0' i hi
    exact (scalar_right_congr q' F' one hE).eqTrans (hL.andE₁.eqTrans hE.eqSymm)
  have hIdem : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift E) (var 0)) (entry (Syn.shift E) (var 0)) ≐
      entry (Syn.shift E) (var 0)) := by
    dsimp only [E]
    ipra_enter [hi] with [hq, hF, hR, hz, hzK, hRed0, hIdem0] using
      [subst_coeffMul, subst_entry, subst_idemLiftTable]
    ipra_scope i sh Δ shifting [q, F, R, S, z, K, r, E0, A0]
    have hR0 : Δ ⊢[PRAAx] coeffScale q' F' one (entry E0' i) ≐ entry E0' i := by
      ipra_elim hRed0 at i with [hi] using
        [q', F', r', E0', i, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffScale, subst_entry]
    have hI0 : Δ ⊢[PRAAx] coeffSub q' F' (coeffMul q' F' R' S' (entry E0' i) (entry E0' i))
        (entry E0' i) ≐ coeffMul q' F' R' S' z' (entry A0' i) := by
      ipra_elim hIdem0 at i with [hi] using
        [q', F', R', S', z', r', E0', A0', i, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffSub, subst_coeffMul, subst_entry]
    have hL := idem_hensel_lift q' F' R' S' z' K' (entry E0' i) (entry A0' i) hq hF hR hz hzK hR0 hI0
    have hE := idemLiftTable_at (Γ := Δ) q' F' R' S' K' r' E0' i hi
    exact (mul_pair_congr q' F' R' S' hE hE).eqTrans (hL.andE₂.andE₁.eqTrans hE.eqSymm)
  have hCong : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      entry (Syn.shift E) (var 0) ≐
        coeffAdd (Syn.shift q) (Syn.shift F) (entry (Syn.shift E0) (var 0))
          (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
            (Syn.shift z)
            (idemWitC (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
              (Syn.shift z) (entry (Syn.shift E0) (var 0)) (entry (Syn.shift A0) (var 0))
              (Syn.shift K)))) := by
    dsimp only [E]
    ipra_enter [hi] with [hq, hF, hR, hz, hzK, hRed0, hIdem0] using
      [subst_entry, subst_idemLiftTable, subst_coeffAdd, subst_coeffMul, subst_idemWitC]
    ipra_scope i sh Δ shifting [q, F, R, S, z, K, r, E0, A0]
    have hR0 : Δ ⊢[PRAAx] coeffScale q' F' one (entry E0' i) ≐ entry E0' i := by
      ipra_elim hRed0 at i with [hi] using
        [q', F', r', E0', i, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffScale, subst_entry]
    have hI0 : Δ ⊢[PRAAx] coeffSub q' F' (coeffMul q' F' R' S' (entry E0' i) (entry E0' i))
        (entry E0' i) ≐ coeffMul q' F' R' S' z' (entry A0' i) := by
      ipra_elim hIdem0 at i with [hi] using
        [q', F', R', S', z', r', E0', A0', i, Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_coeffSub, subst_coeffMul, subst_entry]
    have hL := idem_hensel_lift q' F' R' S' z' K' (entry E0' i) (entry A0' i) hq hF hR hz hzK hR0 hI0
    have hE := idemLiftTable_at (Γ := Δ) q' F' R' S' K' r' E0' i hi
    exact hE.eqTrans hL.andE₂.andE₂
  have hOrth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E)) (var 0)) (entry (Syn.shift (Syn.shift E)) (var 1)) ≐
        coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F)))) := by
    dsimp only [E]
    ipra_enter [hi] with [hq, hF, hR, hz, hzK, hIdem, hCong, hOrth0] using
      [subst_coeffMul, subst_entry, subst_coeffZero, subst_idemLiftTable,
       subst_coeffAdd, subst_idemWitC]
    ipra_scope i sh1 Δ1 shifting
      [q1 := q, F1 := F, R1 := R, S1 := S, z1 := z, K1 := K, r1 := r, E01 := E0, A01 := A0, B01 := B0]
    ipra_enter [hj] with [hq, hF, hR, hz, hzK, hi, hIdem, hCong, hOrth0] using
      [subst_coeffMul, subst_entry, subst_coeffZero, subst_idemLiftTable,
       subst_coeffAdd, subst_idemWitC]
    ipra_scope j sh2 Δ2 shifting
      [q2 := q1, F2 := F1, R2 := R1, S2 := S1, z2 := z1, K2 := K1, r2 := r1,
       E02 := E01, A02 := A01, B02 := B01, i2 := i]
    have hq2 : Δ2 ⊢[PRAAx] le two q2 := by simpa [q2, q1, Syn.shift] using hq
    have hF2 : Δ2 ⊢[PRAAx] le one F2 := by simpa [F2, F1, Syn.shift] using hF
    have hR2 : Δ2 ⊢[PRAAx] lt R2 (pw q2 F2) := by
      simpa [q2, F2, R2, q1, F1, R1, Syn.shift, pw] using hR
    have hzK2 : Δ2 ⊢[PRAAx] coeffPower q2 F2 R2 S2 z2 K2 ≐ coeffZero q2 F2 := by
      simpa [q2, F2, R2, S2, z2, K2, q1, F1, R1, S1, z1, K1, Syn.shift] using hzK
    have pos2 : Δ2 ⊢[PRAAx] le one q2 := le_trans Common.one_le_two hq2
    have hi_r : Δ2 ⊢[PRAAx] lt i2 r2 := hi
    have hj_r : Δ2 ⊢[PRAAx] lt j r2 := lt_of_lt_of_le hj (le_of_lt hi_r)
    have hEi_idem : Δ2 ⊢[PRAAx] coeffMul q2 F2 R2 S2
        (entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) i2)
        (entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) i2) ≐
        entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) i2 := by
      ipra_elim hIdem at i2 with [hi_r] using
        [E, q2, F2, R2, S2, K2, r2, E02, i2, q1, F1, R1, S1, K1, r1, E01, i,
         Syn.shift, subst_up_shift_raw, subst_inst_shift_raw, subst_coeffMul, subst_entry, subst_idemLiftTable]
    have hEj_idem : Δ2 ⊢[PRAAx] coeffMul q2 F2 R2 S2
        (entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) j)
        (entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) j) ≐
        entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) j := by
      ipra_elim hIdem at j with [hj_r] using
        [E, q2, F2, R2, S2, K2, r2, E02, j, q1, F1, R1, S1, K1, r1, E01,
         Syn.shift, subst_up_shift_raw, subst_inst_shift_raw, subst_coeffMul, subst_entry, subst_idemLiftTable]
    have hEi_c : Δ2 ⊢[PRAAx] entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) i2 ≐
        coeffAdd q2 F2 (entry E02 i2)
          (coeffMul q2 F2 R2 S2 z2 (idemWitC q2 F2 R2 S2 z2 (entry E02 i2) (entry A02 i2) K2)) := by
      ipra_elim hCong at i2 with [hi_r] using
        [E, q2, F2, R2, S2, z2, K2, r2, E02, A02, i2, q1, F1, R1, S1, z1, K1, r1, E01, A01, i,
         Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_entry, subst_idemLiftTable, subst_coeffAdd, subst_coeffMul, subst_idemWitC]
    have hEj_c : Δ2 ⊢[PRAAx] entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) j ≐
        coeffAdd q2 F2 (entry E02 j)
          (coeffMul q2 F2 R2 S2 z2 (idemWitC q2 F2 R2 S2 z2 (entry E02 j) (entry A02 j) K2)) := by
      ipra_elim hCong at j with [hj_r] using
        [E, q2, F2, R2, S2, z2, K2, r2, E02, A02, j, q1, F1, R1, S1, z1, K1, r1, E01, A01,
         Syn.shift, subst_up_shift_raw, subst_inst_shift_raw,
         subst_entry, subst_idemLiftTable, subst_coeffAdd, subst_coeffMul, subst_idemWitC]
    have hOi : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i2) ⟶
        coeffMul (Syn.shift q2) (Syn.shift F2) (Syn.shift R2) (Syn.shift S2)
          (entry (Syn.shift E02) (var 0)) (entry (Syn.shift E02) (Syn.shift i2)) ≐
        coeffMul (Syn.shift q2) (Syn.shift F2) (Syn.shift R2) (Syn.shift S2)
          (Syn.shift z2) (entry (Syn.shift B02) (pairT (var 0) (Syn.shift i2)))) := by
      ipra_elim hOrth0 at i2 with [hi_r] using
        [q2, F2, R2, S2, z2, r2, E02, B02, i2, q1, F1, R1, S1, z1, r1, E01, B01, i,
         Syn.shift, Syn.up_succ, subst_up_shift_raw, subst_inst_shift_raw,
         subst_lt, subst_coeffMul, subst_entry, subst_pairT]
    have h0ji : Δ2 ⊢[PRAAx] coeffMul q2 F2 R2 S2 (entry E02 j) (entry E02 i2) ≐
        coeffMul q2 F2 R2 S2 z2 (entry B02 (pairT j i2)) := by
      ipra_elim hOi at j with [hj] using
        [j, i2, i, Syn.shift, subst_inst_shift_raw, subst_coeffMul, subst_entry, subst_pairT]
    let mul := coeffMul q2 F2 R2 S2
    let ej := entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) j
    let ei := entry (idemLiftTable q2 F2 R2 S2 K2 r2 E02) i2
    let cj := idemWitC q2 F2 R2 S2 z2 (entry E02 j) (entry A02 j) K2
    let ci := idemWitC q2 F2 R2 S2 z2 (entry E02 i2) (entry A02 i2) K2
    have hProdZ : Δ2 ⊢[PRAAx] mul ej ei ≐ mul z2
        (coeffAdd q2 F2 (coeffAdd q2 F2 (entry B02 (pairT j i2)) (mul ci (entry E02 j)))
          (mul cj (coeffAdd q2 F2 (entry E02 i2) (mul z2 ci)))) := by
      refine (mul_pair_congr q2 F2 R2 S2 hEj_c hEi_c).eqTrans ?_
      refine (add_mul_vec q2 F2 R2 S2 (entry E02 j) (mul z2 cj) _ pos2).eqTrans ?_
      refine (sum_congr q2 F2
        ((mul_add_vec q2 F2 R2 S2 (entry E02 j) (entry E02 i2) (mul z2 ci) pos2).eqTrans
          (sum_congr q2 F2 h0ji
            ((coeff_mul_comm q2 F2 R2 S2 (entry E02 j) (mul z2 ci) pos2 hF2).eqTrans
              (coeff_mul_assoc q2 F2 R2 S2 z2 ci (entry E02 j) hq2 hF2 hR2))))
        (coeff_mul_assoc q2 F2 R2 S2 z2 cj _ hq2 hF2 hR2)).eqTrans ?_
      refine (sum_congr q2 F2
        (mul_add_vec q2 F2 R2 S2 z2 (entry B02 (pairT j i2)) (mul ci (entry E02 j)) pos2).eqSymm
        (.eqRefl _)).eqTrans ?_
      exact (mul_add_vec q2 F2 R2 S2 z2 _ _ pos2).eqSymm
    simpa [q2, F2, R2, S2, K2, r2, E02, q1, F1, R1, S1, K1, r1, E01, i2, i, j, ej, ei,
      Syn.shift, subst_idemLiftTable] using
      idem_orthogonal_of_nilpotent_prod q2 F2 R2 S2 z2 K2 ej ei _ hq2 hF2 hR2
        hzK2 hEj_idem hEi_idem hProdZ
  let Csum := idemLiftWitSum q F R S z K r E0 A0
  have hSumDiff : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffSum jetEntry q F r E) ≐
      coeffMul q F R S z (coeffSub q F c0 Csum) := by
    have hSumCong : Γ ⊢[PRAAx] coeffSum jetEntry q F r E ≐
        coeffAdd q F (coeffSum jetEntry q F r E0) (coeffMul q F R S z Csum) :=
      idem_lift_sum_prefix q F R S z K r E0 A0 E r hq (le_refl r) hCong
    have hS_red : Γ ⊢[PRAAx] coeffScale q F one (coeffSum jetEntry q F r E) ≐
        coeffSum jetEntry q F r E := coeff_sum_jet_reduced q F r E pos hRed
    have hS0_red : Γ ⊢[PRAAx] coeffScale q F one (coeffSum jetEntry q F r E0) ≐
        coeffSum jetEntry q F r E0 := coeff_sum_jet_reduced q F r E0 pos hRed0
    have hzc_red : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S z c0) ≐ coeffMul q F R S z c0 :=
      one_product q F R S z c0 pos
    have hzC_red : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S z Csum) ≐
        coeffMul q F R S z Csum := one_product q F R S z Csum pos
    have hu_eq : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S z (coeffSub q F c0 Csum))
        (coeffSum jetEntry q F r E) ≐ coeffUnit q F R S := by
      refine (sum_congr q F (coeff_mul_sub_right q F R S z c0 Csum pos hF) hSumCong).eqTrans ?_
      refine (add_assoc_vec q F _ (coeffSum jetEntry q F r E0) (coeffMul q F R S z Csum) pos).eqSymm.eqTrans ?_
      refine (sum_congr q F (add_comm_vec q F _ (coeffSum jetEntry q F r E0)) (.eqRefl _)).eqTrans ?_
      refine (add_assoc_vec q F (coeffSum jetEntry q F r E0) _ (coeffMul q F R S z Csum) pos).eqTrans ?_
      refine (sum_congr q F (.eqRefl _) (coeff_sub_add_cancel_of_red q F _ _ pos hzc_red hzC_red)).eqTrans ?_
      refine (add_comm_vec q F (coeffSum jetEntry q F r E0) (coeffMul q F R S z c0)).eqTrans ?_
      exact (sum_congr q F hSum0.eqSymm (.eqRefl _)).eqTrans
        (coeff_sub_add_cancel_of_red q F (coeffUnit q F R S) _ pos
          (coeff_unit_one q F R S hq hF hR) hS0_red)
    exact (coeffSub_congr q F hu_eq.eqSymm (.eqRefl _)).eqTrans
      (coeff_add_sub_cancel_of_red q F (coeffMul q F R S z (coeffSub q F c0 Csum)) _ pos
        (one_product q F R S z _ pos) hS_red)
  have hComplete := idem_finite_sum_complete q F R S z K r E (coeffSub q F c0 Csum)
    (coeffUnit q F R S) hq hF hR hzK hRed hIdem hOrth hSumDiff (coeff_unit_one q F R S hq hF hR)
  exact .andI hRed (.andI hIdem (.andI hOrth (.andI hComplete.andE₁ hCong)))

/-- Direct Peirce decomposition `A = ∑_{i<r} A · E_i` for any reduced `A` over a Hensel-lifted
complete orthogonal idempotent family `E = idemLiftTable q F R S K r E0`. -/
theorem idem_peirce_decompose_family (q F R S z K r E0 A0 B0 c0 A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hRed0 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift E0) (var 0)) ≐
        entry (Syn.shift E0) (var 0)))
    (hIdem0 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      coeffSub (Syn.shift q) (Syn.shift F)
        (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (entry (Syn.shift E0) (var 0)) (entry (Syn.shift E0) (var 0)))
        (entry (Syn.shift E0) (var 0)) ≐
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift z) (entry (Syn.shift A0) (var 0))))
    (hOrth0 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (entry (Syn.shift (Syn.shift E0)) (var 0)) (entry (Syn.shift (Syn.shift E0)) (var 1)) ≐
        coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S))
          (Syn.shift (Syn.shift z)) (entry (Syn.shift (Syn.shift B0)) (pairT (var 0) (var 1))))))
    (hSum0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffSum jetEntry q F r E0) ≐
      coeffMul q F R S z c0)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    let E := idemLiftTable q F R S K r E0
    Γ ⊢[PRAAx] A ≐ coeffSum jetEntry q F r (jetAct q F R S r A E) := by
  intro E
  have pos := le_trans Common.one_le_two hq
  have hL := idem_lift_family q F R S z K r E0 A0 B0 c0 hq hF hR hz hzK hRed0 hIdem0 hOrth0 hSum0
  refine (coeff_mul_unit_of_red q F R S A hq hF hR hA).eqSymm.eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl A) hL.andE₂.andE₂.andE₂.andE₁.eqSymm).eqTrans ?_
  refine fold_product jetEntry jetEntry q F R S A r E (jetAct q F R S r A E) pos ?_
  ipra_enter [hi] using [subst_jetAct]
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _)).eqTrans
    ((jet_act_at _ _ _ _ _ _ _ (var 0) hi).eqSymm.eqTrans (jet_entry _ _).eqSymm)

/-- Any `coeffHom` commutes with `idemNext`. -/
theorem coeff_map_idemNext (φ : PTm 2) (q F R S q' F' R' S' x e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (idemNext q F R S e) x ≐ idemNext q' F' R' S' (inst2 φ e x) := by
  unfold idemNext
  refine (coeff_map_add φ q F R S q' F' R' S' x e _ hom).eqTrans ?_
  refine sum_congr q' F' (.eqRefl _) ?_
  refine (coeff_map_mul φ q F R S q' F' R' S' x _ _ hom).eqTrans ?_
  refine mul_pair_congr q' F' R' S' ?_ ?_
  · refine (coeff_map_sub φ q F R S q' F' R' S' x _ e hq hF hR hq' hF' hR' hom).eqTrans ?_
    exact coeffSub_congr q' F' (coeff_map_mul φ q F R S q' F' R' S' x e e hom) (.eqRefl _)
  · refine (coeff_map_sub φ q F R S q' F' R' S' x _ _ hq hF hR hq' hF' hR' hom).eqTrans ?_
    exact coeffSub_congr q' F' hom.andE₂.andE₁
      (coeff_map_scale_of_hom φ q F R S q' F' R' S' x two e hq hF hR hq' hF' hR' hom)

/-- Any `coeffHom` commutes with `idemIter`. -/
theorem coeff_map_idemIter (φ : PTm 2) (q F R S q' F' R' S' x e0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (idemIter q F R S e0 s) x ≐
      idemIter q' F' R' S' (inst2 φ e0 x) s := by
  ipra_induct s using [subst_inst2, subst_idemIter]
  · exact (congrInst2 φ (idemIter_zero _ _ _ _ _) (.eqRefl x)).eqTrans
      (idemIter_zero _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq, hF, hR, hq', hF', hR', hom] using
      [subst_coeffHom, subst_inst2, subst_idemIter, pw]
    ipra_scope k sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
      q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, e01 := e0]
    have hstep : Δ ⊢[PRAAx] idemNext q'1 F'1 R'1 S'1 (inst2 φ (idemIter q1 F1 R1 S1 e01 k) x1) ≐
        idemNext q'1 F'1 R'1 S'1 (idemIter q'1 F'1 R'1 S'1 (inst2 φ e01 x1) k) := by
      ipra_rw [ih] using [subst_idemNext]
    exact (congrInst2 φ (idemIter_succ q1 F1 R1 S1 e01 k) (.eqRefl x1)).eqTrans
      ((coeff_map_idemNext φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1
          (idemIter q1 F1 R1 S1 e01 k) hq hF hR hq' hF' hR' hom).eqTrans
        (hstep.eqTrans (idemIter_succ q'1 F'1 R'1 S'1 (inst2 φ e01 x1) k).eqSymm))

/-- Any `coeffHom` preserves Hensel idempotent lifts and agrees with the direct lift in the target. -/
theorem hom_preserves_idem_lift (φ : PTm 2) (q F R S q' F' R' S' x z K e0 a0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (he0 : Γ ⊢[PRAAx] coeffScale q F one e0 ≐ e0)
    (hidem0 : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S e0 e0) e0 ≐ coeffMul q F R S z a0) :
    let E := idemIter q F R S e0 K
    let C := idemWitC q F R S z e0 a0 K
    Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ E x) ≐ inst2 φ E x ⋏
      coeffMul q' F' R' S' (inst2 φ E x) (inst2 φ E x) ≐ inst2 φ E x ⋏
      inst2 φ E x ≐ coeffAdd q' F' (inst2 φ e0 x) (coeffMul q' F' R' S' (inst2 φ z x) (inst2 φ C x)) ⋏
      inst2 φ E x ≐ idemIter q' F' R' S' (inst2 φ e0 x) K := by
  intro E C
  have hl := idem_hensel_lift q F R S z K e0 a0 hq hF hR hz hzK he0 hidem0
  have hEred : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ E x) ≐ inst2 φ E x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x E hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hl.andE₁ (.eqRefl x))
  have hEidem : Γ ⊢[PRAAx] coeffMul q' F' R' S' (inst2 φ E x) (inst2 φ E x) ≐ inst2 φ E x :=
    (coeff_map_mul φ q F R S q' F' R' S' x E E hom).eqSymm.eqTrans
      (congrInst2 φ hl.andE₂.andE₁ (.eqRefl x))
  have hEC : Γ ⊢[PRAAx] inst2 φ E x ≐
      coeffAdd q' F' (inst2 φ e0 x) (coeffMul q' F' R' S' (inst2 φ z x) (inst2 φ C x)) :=
    (congrInst2 φ hl.andE₂.andE₂ (.eqRefl x)).eqTrans
      ((coeff_map_add φ q F R S q' F' R' S' x e0 (coeffMul q F R S z C) hom).eqTrans
        (sum_congr q' F' (.eqRefl _) (coeff_map_mul φ q F R S q' F' R' S' x z C hom)))
  have hIter := coeff_map_idemIter φ q F R S q' F' R' S' x e0 K hq hF hR hq' hF' hR' hom
  exact .andI hEred (.andI hEidem (.andI hEC hIter))

/-- Constructive `p`-adic idempotent lifting modulo `p^k` (`p ≥ 2`, `k ≥ 1`). -/
theorem padic_idem_lift (p k F R S e0 a0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one e0 ≐ e0)
    (hidem0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffMul (pw p k) F R S e0 e0) e0 ≐
      coeffScale (pw p k) F p a0) :
    let q := pw p k
    let z := coeffScale q F p (coeffUnit q F R S)
    let E := idemIter q F R S e0 k
    let C := idemWitC q F R S z e0 a0 k
    Γ ⊢[PRAAx] coeffScale q F one E ≐ E ⋏
      coeffMul q F R S E E ≐ E ⋏
      E ≐ coeffAdd q F e0 (coeffScale q F p C) := by
  intro q z E C
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p _ pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S (coeffUnit q F R S) k hp hk hF hR (le_refl k)
  have hidem0' : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S e0 e0) e0 ≐ coeffMul q F R S z a0 :=
    hidem0.eqTrans (coeff_scale_eq_mul_scaled_unit q F R S p a0 hq hF hR)
  have hl := idem_hensel_lift q F R S z k e0 a0 hq hF hR hz hzK he0 hidem0'
  exact .andI hl.andE₁ (.andI hl.andE₂.andE₁
    (hl.andE₂.andE₂.eqTrans (sum_congr q F (.eqRefl e0)
      (coeff_scale_eq_mul_scaled_unit q F R S p C hq hF hR).eqSymm)))

/-- Constructive uniformizer/parameter idempotent lifting modulo `p^k`, when `X^e = p • U0`. -/
theorem parameter_idem_lift (p k F R S X e U0 e0 a0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (he0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one e0 ≐ e0)
    (hidem0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffMul (pw p k) F R S e0 e0) e0 ≐
      coeffMul (pw p k) F R S X a0) :
    let q := pw p k
    let E := idemIter q F R S e0 (e * k)
    let C := idemWitC q F R S X e0 a0 (e * k)
    Γ ⊢[PRAAx] coeffScale q F one E ≐ E ⋏
      coeffMul q F R S E E ≐ E ⋏
      E ≐ coeffAdd q F e0 (coeffMul q F R S X C) :=
  idem_hensel_lift (pw p k) F R S X (e * k) e0 a0 hq hF hR hX
    (coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe) he0 hidem0

end IdempotentLifting

/-! ## Section 2: Unramified Root Lifts in Towers, Uniformizer Normalization & Cauchy Products -/

section TowerUnramifiedLift

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]

omit [ModularCoefficients] in
/-- When `X^D = p • U0` (`D ≥ 1`) and `U0 · V0 = 1`, any mod-`(p, X)` derivative inverse
`1 - f'(w0) · u0 = X · v0 + p · c0` converts explicitly into a mod-`X` inverse
`1 - f'(w0) · u0 = X · (v0 + X^(D - 1) · (V0 · c0))`. -/
theorem parameter_deriv_inv_of_mod_p_X (q F R S p X D U0 V0 w0 M A u0 v0 c0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (hXD : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0)
    (hUV0 : Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐
        coeffAdd q F (coeffMul q F R S X v0) (coeffScale q F p c0)) :
    Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐
        coeffMul q F R S X
          (coeffAdd q F v0 (coeffMul q F R S (coeffPower q F R S X (pred D)) (coeffMul q F R S V0 c0))) := by
  have pos := le_trans Common.one_le_two hq
  have hp_fac := scale_p_eq_mul_param q F R S p X D U0 V0 c0 hq hF hR hD hXD hUV0
  exact hinv0.eqTrans ((sum_congr q F (.eqRefl (coeffMul q F R S X v0)) hp_fac).eqTrans
    (mul_add_vec q F R S X v0 _ pos).eqSymm)

/-- Lifting an unramified simple root modulo `(p, X)` to an exact root in a ramified tower
`X^D = p • U0` (`U0 · V0 = 1`) modulo `p^k`. -/
theorem tower_unramified_root_lift (p k F R S M A X D U0 V0 w0 u0 a0 v0 c0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hUV0 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval (pw p k) F R S w0 M A ≐ coeffMul (pw p k) F R S X a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffAdd (pw p k) F (coeffMul (pw p k) F R S X v0) (coeffScale (pw p k) F p c0)) :
    let q := pw p k
    let b0 := coeffAdd q F v0 (coeffMul q F R S (coeffPower q F R S X (pred D)) (coeffMul q F R S V0 c0))
    let W := newtonRoot q F R S M A w0 u0 (D * k)
    let U := newtonInv q F R S M A w0 u0 (D * k)
    let C := newtonWitC q F R S M A X w0 u0 a0 b0 (D * k)
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      packedEval q F R S W M A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W M A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S X C) :=
  parameter_hensel_exact_root p k F R S M A X D U0 w0 u0 a0
    (coeffAdd (pw p k) F v0 (coeffMul (pw p k) F R S (coeffPower (pw p k) F R S X (pred D))
      (coeffMul (pw p k) F R S V0 c0)))
    hq hF hR hX hXD hw0 hu0 hf0
    (parameter_deriv_inv_of_mod_p_X (pw p k) F R S p X D U0 V0 w0 M A u0 v0 c0
      hq hF hR hD hXD hUV0 hinv0)

/-- Monic top-power consequence `W^a = - ∑_{i<a} A_i · W^i` for a tower unramified root lift of a
monic degree-`a` polynomial. -/
theorem tower_unramified_monic_power (p k F R S a A X D U0 V0 w0 u0 a0 v0 c0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hUV0 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hAa : Γ ⊢[PRAAx] entry A a ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval (pw p k) F R S w0 (succ a) A ≐ coeffMul (pw p k) F R S X a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 (succ a) A) u0) ≐
        coeffAdd (pw p k) F (coeffMul (pw p k) F R S X v0) (coeffScale (pw p k) F p c0)) :
    let q := pw p k
    let W := newtonRoot q F R S (succ a) A w0 u0 (D * k)
    Γ ⊢[PRAAx] coeffPower q F R S W a ≐ coeffNeg q F (packedEval q F R S W a A) := by
  have hLift := tower_unramified_root_lift p k F R S (succ a) A X D U0 V0 w0 u0 a0 v0 c0
    hq hF hR hD hX hXD hUV0 hw0 hu0 hf0 hinv0
  exact packed_eval_monic_power_eq (pw p k) F R S _ a A hq hF hR hAa hLift.andE₂.andE₂.andE₁

/-- Uniqueness of reduced roots in a ramified tower `X^D = p • U0` sharing `(w0, u0)` modulo `X`. -/
theorem tower_unramified_root_unique (p k F R S M A X D U0 V0 w0 u0 v0 c0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hUV0 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hw0_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hv : Γ ⊢[PRAAx] coeffScale (pw p k) F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale (pw p k) F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] packedEval (pw p k) F R S v M A ≐ coeffZero (pw p k) F)
    (hfw : Γ ⊢[PRAAx] packedEval (pw p k) F R S w M A ≐ coeffZero (pw p k) F)
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd (pw p k) F w0 (coeffMul (pw p k) F R S X c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd (pw p k) F w0 (coeffMul (pw p k) F R S X c2))
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffAdd (pw p k) F (coeffMul (pw p k) F R S X v0) (coeffScale (pw p k) F p c0)) :
    Γ ⊢[PRAAx] v ≐ w :=
  parameter_hensel_root_unique p k F R S M A X D U0 w0 u0
    (coeffAdd (pw p k) F v0 (coeffMul (pw p k) F R S (coeffPower (pw p k) F R S X (pred D))
      (coeffMul (pw p k) F R S V0 c0)))
    c1 c2 v w hq hF hR hX hXD hw0_red hv hw hfv hfw hv0 hw0
    (parameter_deriv_inv_of_mod_p_X (pw p k) F R S p X D U0 V0 w0 M A u0 v0 c0
      hq hF hR hD hXD hUV0 hinv0)

/-- Any `coeffHom φ` pushes an unramified tower root `(W, U)` to an exact simple root of `A`
in the target coefficient algebra. -/
theorem tower_root_hom_eval (φ : PTm 2) (p k F R S q' F' R' S' x M A X D U0 V0 w0 u0 a0 v0 c0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hD : Γ ⊢[PRAAx] le one D)
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) F R S q' F' R' S' x)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hUV0 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval (pw p k) F R S w0 M A ≐ coeffMul (pw p k) F R S X a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffAdd (pw p k) F (coeffMul (pw p k) F R S X v0) (coeffScale (pw p k) F p c0)) :
    let q := pw p k
    let b0 := coeffAdd q F v0 (coeffMul q F R S (coeffPower q F R S X (pred D)) (coeffMul q F R S V0 c0))
    let W := newtonRoot q F R S M A w0 u0 (D * k)
    let U := newtonInv q F R S M A w0 u0 (D * k)
    let C := newtonWitC q F R S M A X w0 u0 a0 b0 (D * k)
    Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ W x) ≐ inst2 φ W x ⋏
      coeffScale q' F' one (inst2 φ U x) ≐ inst2 φ U x ⋏
      packedEval q' F' R' S' (inst2 φ W x) M A ≐ coeffZero q' F' ⋏
      coeffMul q' F' R' S' (packedDeriv q' F' R' S' (inst2 φ W x) M A) (inst2 φ U x) ≐
        coeffUnit q' F' R' S' ⋏
      inst2 φ W x ≐ coeffAdd q' F' (inst2 φ w0 x) (coeffMul q' F' R' S' (inst2 φ X x) (inst2 φ C x)) :=
  hom_preserves_hensel_root φ (pw p k) F R S q' F' R' S' x M A X (D * k) w0 u0 a0
    (coeffAdd (pw p k) F v0 (coeffMul (pw p k) F R S (coeffPower (pw p k) F R S X (pred D))
      (coeffMul (pw p k) F R S V0 c0)))
    hq hF hR hq' hF' hR' hom hX
    (coeff_parameter_nilpotent p k F R S X D U0 hq hF hR hXD) hw0 hu0 hf0
    (parameter_deriv_inv_of_mod_p_X (pw p k) F R S p X D U0 V0 w0 M A u0 v0 c0
      hq hF hR hD hXD hUV0 hinv0)

/-- Frobenius compatibility: the image `φ(W)` under any `coeffHom φ` (for instance mod `p`)
equals any reduced target root `Wbar` congruent to `φ(w0)` modulo `φ(X)`. -/
theorem tower_root_mod_p_eq_frobenius (φ : PTm 2)
    (p k F R S q' F' R' S' x M A X D U0 V0 w0 u0 a0 v0 c0 c2 Wbar : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hD : Γ ⊢[PRAAx] le one D)
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) F R S q' F' R' S' x)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hUV0 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval (pw p k) F R S w0 M A ≐ coeffMul (pw p k) F R S X a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffAdd (pw p k) F (coeffMul (pw p k) F R S X v0) (coeffScale (pw p k) F p c0))
    (hWbar_red : Γ ⊢[PRAAx] coeffScale q' F' one Wbar ≐ Wbar)
    (hfWbar : Γ ⊢[PRAAx] packedEval q' F' R' S' Wbar M A ≐ coeffZero q' F')
    (hWbar_cong : Γ ⊢[PRAAx] Wbar ≐
      coeffAdd q' F' (inst2 φ w0 x) (coeffMul q' F' R' S' (inst2 φ X x) c2)) :
    Γ ⊢[PRAAx] inst2 φ (newtonRoot (pw p k) F R S M A w0 u0 (D * k)) x ≐ Wbar :=
  hom_hensel_root_eq_unique φ (pw p k) F R S q' F' R' S' x M A X (D * k) w0 u0 a0
    (coeffAdd (pw p k) F v0 (coeffMul (pw p k) F R S (coeffPower (pw p k) F R S X (pred D))
      (coeffMul (pw p k) F R S V0 c0)))
    c2 Wbar hq hF hR hq' hF' hR' hom hX
    (coeff_parameter_nilpotent p k F R S X D U0 hq hF hR hXD) hw0 hu0 hf0
    (parameter_deriv_inv_of_mod_p_X (pw p k) F R S p X D U0 V0 w0 M A u0 v0 c0
      hq hF hR hD hXD hUV0 hinv0)
    hWbar_red hfWbar hWbar_cong

/-- Polynomial uniformizer normalization: if `X^D = p • U1`, `U1 · V1 = 1`, `U1 = B(w0)`,
`W = w0 + X · C_W`, and `p ∤ D` (`rem (D * d_inv) p = 1`), then `U2 := B(W)` is invertible
with explicit inverse `V2` and there is an invertible unit `W_norm` (`W_norm · W_inv = 1`) such
that `X' := W_norm · X` satisfies `(X')^D = p • U2` and `X' ≡ X (mod X^2)`. -/
theorem tower_poly_uniformizer_normalize (p k F R S X D U1 V1 w0 MU B W C_W d_inv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U1)
    (hUV1 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U1 V1 ≐ coeffUnit (pw p k) F R S)
    (hU1 : Γ ⊢[PRAAx] U1 ≐ packedEval (pw p k) F R S w0 MU B)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F w0 (coeffMul (pw p k) F R S X C_W))
    (hDinv : Γ ⊢[PRAAx] rem (D * d_inv) p ≐ one) :
    let q := pw p k
    let mul := coeffMul q F R S
    let unit := coeffUnit q F R S
    let U2 := packedEval q F R S W MU B
    let delta := mul C_W (packedFirstQuot q F R S w0 (mul X C_W) MU B)
    let V2 := mul V1 (geometric q F R S (coeffNeg q F (mul X (mul V1 delta))) (D * k))
    let a0 := mul delta V1
    let C := coeffAdd q F unit (mul X a0)
    let u0 := coeffScale q F d_inv unit
    let b_d := mul (coeffPower q F R S X (pred D))
      (mul V1 (coeffNeg q F (coeffScale q F (quo (D * d_inv) p) unit)))
    let W_norm := nthRootIter q F R S C D unit u0 (D * k)
    let WitC := nthRootWitC q F R S C D X unit u0 (coeffNeg q F a0) b_d (D * k)
    let W_inv := geometric q F R S (coeffNeg q F (mul X WitC)) (D * k)
    let X' := mul W_norm X
    Γ ⊢[PRAAx] coeffScale q F one W_norm ≐ W_norm ⋏
      coeffScale q F one W_inv ≐ W_inv ⋏
      coeffScale q F one X' ≐ X' ⋏
      coeffScale q F one U2 ≐ U2 ⋏
      coeffScale q F one V2 ≐ V2 ⋏
      mul W_norm W_inv ≐ unit ⋏
      mul U2 V2 ≐ unit ⋏
      coeffPower q F R S X' D ≐ coeffScale q F p U2 ⋏
      X' ≐ coeffAdd q F X (mul (mul X X) WitC) ⋏
      mul W_inv X' ≐ X := by
  intro q mul unit U2 delta V2 a0 C u0 b_d W_norm WitC W_inv X'
  have pos := le_trans Common.one_le_two hq
  have hXK : Γ ⊢[PRAAx] coeffPower q F R S X (D * k) ≐ coeffZero q F :=
    coeff_parameter_nilpotent p k F R S X D U1 hq hF hR hXD
  have hU2_red : Γ ⊢[PRAAx] coeffScale q F one U2 ≐ U2 := packed_eval_reduced q F R S W MU B pos
  have hU2 : Γ ⊢[PRAAx] U2 ≐ coeffAdd q F U1 (mul X delta) := by
    refine (packed_eval_congr q F R S hW (.eqRefl MU) (.eqRefl B)).eqTrans ?_
    refine (packed_eval_add_first q F R S w0 (mul X C_W) MU B hq hF hR).eqTrans ?_
    exact sum_congr q F hU1.eqSymm (coeff_mul_assoc q F R S X C_W _ hq hF hR)
  have hU2V1 : Γ ⊢[PRAAx] mul U2 V1 ≐ coeffAdd q F unit (mul X (mul V1 delta)) := by
    refine (mul_pair_congr q F R S hU2 (.eqRefl V1)).eqTrans ?_
    refine (add_mul_vec q F R S U1 (mul X delta) V1 pos).eqTrans ?_
    refine sum_congr q F hUV1 ?_
    exact (coeff_mul_assoc q F R S X delta V1 hq hF hR).eqTrans
      (mul_pair_congr q F R S (.eqRefl X) (coeff_mul_comm q F R S delta V1 pos hF))
  have hUnit2 := unit_lift_of_add_defect q F R S X (D * k) U2 V1 (mul V1 delta) hq hF hR hXK hU2V1
  have hNorm := parameter_uniformizer_normalize p k F R S X D U1 V1 U2 d_inv delta
    hp hq hF hR hD hX hXD hUV1 hU2_red hU2 hDinv
  exact .andI hNorm.andE₁ (.andI hNorm.andE₂.andE₁ (.andI hNorm.andE₂.andE₂.andE₁
    (.andI hU2_red (.andI hUnit2.andE₁ (.andI hNorm.andE₂.andE₂.andE₂.andE₁
      (.andI hUnit2.andE₂ (.andI hNorm.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hNorm.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
          hNorm.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))))))))

/-- Combining polynomial uniformizer normalization with `TowerKernel.tower_kernel`: in the normalized
coordinates `X'` with `(X')^D = p • U2` and `U2 · V2 = 1`, any tower `A_rows` whose first `I ≤ D`
rows are divisible by `p` factors explicitly as `(X')^I · towerQuotient`. -/
theorem tower_kernel_of_normalized_uniformizer
    (p k F R S X D U1 V1 w0 MU B W C_W d_inv I A_rows H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hD : Γ ⊢[PRAAx] le one D) (hI : Γ ⊢[PRAAx] le I D)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U1)
    (hUV1 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U1 V1 ≐ coeffUnit (pw p k) F R S)
    (hU1 : Γ ⊢[PRAAx] U1 ≐ packedEval (pw p k) F R S w0 MU B)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F w0 (coeffMul (pw p k) F R S X C_W))
    (hDinv : Γ ⊢[PRAAx] rem (D * d_inv) p ≐ one)
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      coeffScale (Syn.shift (pw p k)) (Syn.shift F) one (entry (Syn.shift A_rows) (var 0)) ≐
        coeffScale (Syn.shift (pw p k)) (Syn.shift F) (Syn.shift p) (entry (Syn.shift H) (var 0)))) :
    let q := pw p k
    let mul := coeffMul q F R S
    let delta := mul C_W (packedFirstQuot q F R S w0 (mul X C_W) MU B)
    let V2 := mul V1 (geometric q F R S (coeffNeg q F (mul X (mul V1 delta))) (D * k))
    let a0 := mul delta V1
    let C := coeffAdd q F (coeffUnit q F R S) (mul X a0)
    let u0 := coeffScale q F d_inv (coeffUnit q F R S)
    let W_norm := nthRootIter q F R S C D (coeffUnit q F R S) u0 (D * k)
    let X' := mul W_norm X
    Γ ⊢[PRAAx] towerEval q F R S X' D A_rows ≐
      coeffMul q F R S (coeffPower q F R S X' I) (towerQuotient q F R S X' D I V2 A_rows H) := by
  have hN := tower_poly_uniformizer_normalize p k F R S X D U1 V1 w0 MU B W C_W d_inv
    hp hq hF hR hD hX hXD hUV1 hU1 hW hDinv
  exact tower_kernel (pw p k) F R S _ p D I _ _ A_rows H hq hF hR hI
    hN.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hN.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ low

section ScalarPolyMulDefs

/-- Summand at index `i` of the scalar Cauchy product coefficient `(A · B)_k`. -/
def scalarPolyTerm : PTm 2 :=
  let mk := fstT (var 1)
  let AB := sndT (var 1)
  let M2 := fstT mk
  let k := sndT mk
  let A := fstT AB
  let B := sndT AB
  let d := monus k (var 0)
  monus one (sg (monus (var 0) k)) * sg (monus M2 d) * (entry A (var 0) * entry B d)

/-- Packed parameters `(M2, k, A, B)` for `scalarPolyTerm`. -/
def scalarPolyData (M2 k A B : PTm n) := pairT (pairT M2 k) (pairT A B)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst scalarPolyData

/-- Scalar `k`-th Cauchy product coefficient of degree-`< M1` polynomial `A` and degree-`< M2`
polynomial `B`. -/
def scalarPolyCoeff (M1 M2 A B k : PTm n) :=
  ap2 (sumF scalarPolyTerm) M1 (scalarPolyData M2 k A B)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst scalarPolyCoeff [subst_ap2, subst_scalarPolyData]

private def scalarPolyBody : PTm 2 :=
  let mm := fstT (var 1)
  let AB := sndT (var 1)
  scalarPolyCoeff (fstT mm) (sndT mm) (fstT AB) (sndT AB) (var 0)

private def scalarPolyArgs (M1 M2 A B : PTm n) := pairT (pairT M1 M2) (pairT A B)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst scalarPolyArgs

/-- Scalar polynomial Cauchy product table of length `M1 + M2`. -/
def scalarPolyMul (M1 M2 A B : PTm n) :=
  sequence scalarPolyBody (M1 + M2) (scalarPolyArgs M1 M2 A B)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst scalarPolyMul [subst_sequence, subst_scalarPolyArgs]

omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
/-- Evaluating `scalarPolyMul` at any index `k < M1 + M2` returns `scalarPolyCoeff`. -/
theorem scalarPolyMul_at (M1 M2 A B k : PTm n) (hk : Γ ⊢[PRAAx] lt k (M1 + M2)) :
    Γ ⊢[PRAAx] entry (scalarPolyMul M1 M2 A B) k ≐ scalarPolyCoeff M1 M2 A B k := by
  refine (sequence_decode scalarPolyBody hk).eqTrans ?_
  ipra_eval [scalarPolyBody, scalarPolyArgs, subst_scalarPolyCoeff]

omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
private theorem scalarPolyTerm_at (i M2 k A B : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarPolyTerm i (scalarPolyData M2 k A B) ≐
      monus one (sg (monus i k)) * sg (monus M2 (monus k i)) * (entry A i * entry B (monus k i)) := by
  ipra_eval [scalarPolyTerm, scalarPolyData, PTm.subst_monus, subst_entry]

omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
private theorem scalarPolyTerm_zero_of_gt (i M2 k A B : PTm n) (hki : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] inst2 scalarPolyTerm i (scalarPolyData M2 k A B) ≐ zero := by
  have hInd : Γ ⊢[PRAAx] monus one (sg (monus i k)) ≐ zero := by
    refine (zero_or_succ (monus i k)).orE ?_ ?_
    · have h0 : (monus i k ≐ zero) :: Γ ⊢[PRAAx] le i k := Prf.hyp0
      exact le_lt_absurd _ h0 hki.wk
    · have hS : (monus i k ≐ succ (pred (monus i k))) :: Γ ⊢[PRAAx]
          monus i k ≐ succ (pred (monus i k)) := Prf.hyp0
      have hsg : _ ⊢[PRAAx] sg (monus i k) ≐ one :=
        (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) hS)).eqTrans (sg_succ _)
      exact (congrMonus (.eqRefl one) hsg).eqTrans (monus_self one)
  exact (scalarPolyTerm_at i M2 k A B).eqTrans
    (by ipra_rw [hInd]; ipra_ring)

omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
private theorem scalarPolyTerm_zero_of_ge (i M2 k A B : PTm n)
    (hle : Γ ⊢[PRAAx] le M2 (monus k i)) :
    Γ ⊢[PRAAx] inst2 scalarPolyTerm i (scalarPolyData M2 k A B) ≐ zero := by
  have hsg : Γ ⊢[PRAAx] sg (monus M2 (monus k i)) ≐ zero :=
    (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) hle)).eqTrans sg_zero
  exact (scalarPolyTerm_at i M2 k A B).eqTrans
    (by ipra_rw [hsg]; ipra_ring)

omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
private theorem scalarPolyTerm_active (i M2 k A B : PTm n)
    (hik : Γ ⊢[PRAAx] le i k) (hlt : Γ ⊢[PRAAx] lt (monus k i) M2) :
    Γ ⊢[PRAAx] inst2 scalarPolyTerm i (scalarPolyData M2 k A B) ≐
      entry A i * entry B (monus k i) := by
  have h1 : Γ ⊢[PRAAx] monus one (sg (monus i k)) ≐ one := by
    have hsg : Γ ⊢[PRAAx] sg (monus i k) ≐ zero :=
      (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) hik)).eqTrans sg_zero
    exact (congrMonus (.eqRefl one) hsg).eqTrans (monus_eq_of_right_zero (.eqRefl zero))
  have h2 : Γ ⊢[PRAAx] sg (monus M2 (monus k i)) ≐ one := by
    refine (zero_or_succ (monus M2 (monus k i))).orE ?_ ?_
    · have h0 : (monus M2 (monus k i) ≐ zero) :: Γ ⊢[PRAAx] le M2 (monus k i) := Prf.hyp0
      exact le_lt_absurd _ h0 hlt.wk
    · have hS : (monus M2 (monus k i) ≐ succ (pred (monus M2 (monus k i)))) :: Γ ⊢[PRAAx]
          monus M2 (monus k i) ≐ succ (pred (monus M2 (monus k i))) := Prf.hyp0
      exact (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) hS)).eqTrans (sg_succ _)
  exact (scalarPolyTerm_at i M2 k A B).eqTrans
    (by ipra_rw [h1, h2]; ipra_ring)

end ScalarPolyMulDefs

private def sliceEvalBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let b := sndT (var 1)
  let WM1 := fstT b
  let M2AB := sndT b
  let M2 := fstT M2AB
  let AB := sndT M2AB
  coeffScale (fstT a) (sndT a)
    (inst2 scalarPolyTerm (sndT WM1) (scalarPolyData M2 (var 0) (fstT AB) (sndT AB)))
    (coeffPower (fstT a) (sndT a) (fstT rs) (sndT rs) (fstT WM1) (var 0))

private def sliceEvalData (q F R S W M1 M2 A B : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT W M1) (pairT M2 (pairT A B)))
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst sliceEvalData

private def sliceEvalSum (q F R S W M1 M2 K A B : PTm n) :=
  coeffSum sliceEvalBody q F K (sliceEvalData q F R S W M1 M2 A B)
omit [Coefficients] [ModularCoefficients] [UnitalCoefficients] in
ipra_subst sliceEvalSum [subst_coeffSum, subst_sliceEvalData]

omit [ModularCoefficients] [UnitalCoefficients] in
private theorem sliceEvalBody_at (q F R S W M1 M2 A B k : PTm n) :
    Γ ⊢[PRAAx] inst2 sliceEvalBody k (sliceEvalData q F R S W M1 M2 A B) ≐
      coeffScale q F (inst2 scalarPolyTerm M1 (scalarPolyData M2 k A B))
        (coeffPower q F R S W k) := by
  have hExp : Γ ⊢[PRAAx] inst2 sliceEvalBody k (sliceEvalData q F R S W M1 M2 A B) ≐
      coeffScale q F
        (monus one (sg (monus M1 k)) * sg (monus M2 (monus k M1)) *
          (entry A M1 * entry B (monus k M1)))
        (coeffPower q F R S W k) := by
    ipra_eval [sliceEvalBody, sliceEvalData, scalarPolyTerm, scalarPolyData,
      subst_coeffScale, subst_coeffPower, PTm.subst_monus, subst_entry]
  exact hExp.eqTrans (coeff_scale_congr_scalar q F _ (scalarPolyTerm_at M1 M2 k A B).eqSymm)

omit [UnitalCoefficients] in
private theorem scalar_poly_slice_eval (q F R S W M1 M2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] sliceEvalSum q F R S W M1 M2 (M1 + M2) A B ≐
      coeffMul q F R S (coeffScale q F (entry A M1) (coeffPower q F R S W M1))
        (packedEval q F R S W M2 B) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct M2 using
    [subst_sliceEvalSum, subst_coeffMul, subst_coeffScale, subst_entry, subst_coeffPower, subst_packedEval]
  · have hM : Γ ⊢[PRAAx] M1 + zero ≐ M1 := by ipra_ring
    ipra_rw [hM] using [subst_sliceEvalSum]
    have hLHS : Γ ⊢[PRAAx] sliceEvalSum q F R S W M1 zero M1 A B ≐ coeffZero q F := by
      refine fold_zero sliceEvalBody q F M1 (sliceEvalData q F R S W M1 zero A B) ?_
      ipra_enter [hk] with [pos] using [subst_sliceEvalData]
      refine (sliceEvalBody_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
      refine ModularCoefficients.coeff_scale_dvd _ _ _ _ pos ?_
      exact (congrAp2 remF (scalarPolyTerm_zero_of_gt _ _ _ _ _ hk) (.eqRefl _)).eqTrans (rem_zero _)
    have hRHS : Γ ⊢[PRAAx] coeffMul q F R S
        (coeffScale q F (entry A M1) (coeffPower q F R S W M1))
        (packedEval q F R S W zero B) ≐ coeffZero q F :=
      (mul_pair_congr q F R S (.eqRefl _) (coeff_sum_zero packedEvalTerm q F _)).eqTrans
        (empty_product q F R S _)
    exact hLHS.eqTrans hRHS.eqSymm
  · ipra_step [ih] with [hq, hF, hR, pos] using
      [subst_sliceEvalSum, subst_coeffMul, subst_coeffScale, subst_entry, subst_coeffPower,
       subst_packedEval, pw]
    ipra_scope m sh Δ shifting [q, F, R, S, W, M1, A, B]
    have hBound : Δ ⊢[PRAAx] M1' + succ m ≐ succ (M1' + m) := by ipra_ring
    ipra_rw [hBound] using [subst_sliceEvalSum]
    have hSplit : Δ ⊢[PRAAx] sliceEvalSum q' F' R' S' W' M1' (succ m) (succ (M1' + m)) A' B' ≐
        coeffAdd q' F'
          (sliceEvalSum q' F' R' S' W' M1' (succ m) (M1' + m) A' B')
          (inst2 sliceEvalBody (M1' + m) (sliceEvalData q' F' R' S' W' M1' (succ m) A' B')) :=
      coeff_sum_succ sliceEvalBody q' F' (M1' + m) (sliceEvalData q' F' R' S' W' M1' (succ m) A' B')
    have hPref : Δ ⊢[PRAAx] sliceEvalSum q' F' R' S' W' M1' (succ m) (M1' + m) A' B' ≐
        sliceEvalSum q' F' R' S' W' M1' m (M1' + m) A' B' := by
      refine fold_congr sliceEvalBody sliceEvalBody q' F' (M1' + m) _ _ ?_
      ipra_enter [hk] using [subst_sliceEvalData]
      ipra_scope k sh2 Δ2 shifting
        [q2 := q', F2 := F', R2 := R', S2 := S', W2 := W', M2 := M1', m2 := m, A2 := A', B2 := B']
      refine (sliceEvalBody_at q2 F2 R2 S2 W2 M2 (succ m2) A2 B2 k).eqTrans ?_
      refine Prf.eqTrans ?_ (sliceEvalBody_at q2 F2 R2 S2 W2 M2 m2 A2 B2 k).eqSymm
      refine (lt_or_le k M2).orE ?_ ?_
      · have hlt : (lt k M2 :: Δ2) ⊢[PRAAx] lt k M2 := Prf.hyp0
        exact (coeff_scale_congr_scalar q2 F2 _
            (scalarPolyTerm_zero_of_gt M2 (succ m2) k A2 B2 hlt)).eqTrans
          (coeff_scale_congr_scalar q2 F2 _
            (scalarPolyTerm_zero_of_gt M2 m2 k A2 B2 hlt)).eqSymm
      · have hle : (le M2 k :: Δ2) ⊢[PRAAx] le M2 k := Prf.hyp0
        have hkeq : (le M2 k :: Δ2) ⊢[PRAAx] k ≐ M2 + monus k M2 := eq_add_of_le hle
        have hswap : (le M2 k :: Δ2) ⊢[PRAAx] succ k ≐ succ (monus k M2) + M2 :=
          (congrSucc hkeq).eqTrans (by ipra_ring)
        have hlt_m2 : (le M2 k :: Δ2) ⊢[PRAAx] lt (monus k M2) m2 :=
          le_of_add_le_add_right (le_congr hswap (add_comm M2 m2) hk.wk)
        have hlt_sm2 : (le M2 k :: Δ2) ⊢[PRAAx] lt (monus k M2) (succ m2) :=
          le_trans hlt_m2 (le_succ_self m2)
        exact (coeff_scale_congr_scalar q2 F2 _
            (scalarPolyTerm_active M2 (succ m2) k A2 B2 hle hlt_sm2)).eqTrans
          (coeff_scale_congr_scalar q2 F2 _
            (scalarPolyTerm_active M2 m2 k A2 B2 hle hlt_m2)).eqSymm
    have hsub_eq : Δ ⊢[PRAAx] monus (M1' + m) M1' ≐ m := add_monus' m M1'
    have hlt_top : Δ ⊢[PRAAx] lt (monus (M1' + m) M1') (succ m) :=
      le_congr (congrSucc hsub_eq.eqSymm) (.eqRefl (succ m)) (le_refl (succ m))
    have hTopTerm : Δ ⊢[PRAAx]
        inst2 sliceEvalBody (M1' + m) (sliceEvalData q' F' R' S' W' M1' (succ m) A' B') ≐
        coeffMul q' F' R' S'
          (coeffScale q' F' (entry A' M1') (coeffPower q' F' R' S' W' M1'))
          (coeffScale q' F' (entry B' m) (coeffPower q' F' R' S' W' m)) := by
      have hT1 : Δ ⊢[PRAAx]
          inst2 sliceEvalBody (M1' + m) (sliceEvalData q' F' R' S' W' M1' (succ m) A' B') ≐
          coeffScale q' F' (entry A' M1' * entry B' m) (coeffPower q' F' R' S' W' (M1' + m)) :=
        (sliceEvalBody_at q' F' R' S' W' M1' (succ m) A' B' (M1' + m)).eqTrans
          (coeff_scale_congr_scalar q' F' _
            ((scalarPolyTerm_active M1' (succ m) (M1' + m) A' B' (le_add_right M1' m) hlt_top).eqTrans
              (congrMul (.eqRefl _) (entry_congr (.eqRefl B') hsub_eq))))
      have hT2 : Δ ⊢[PRAAx] coeffMul q' F' R' S'
          (coeffScale q' F' (entry A' M1') (coeffPower q' F' R' S' W' M1'))
          (coeffScale q' F' (entry B' m) (coeffPower q' F' R' S' W' m)) ≐
          coeffScale q' F' (entry A' M1' * entry B' m) (coeffPower q' F' R' S' W' (M1' + m)) :=
        (coeff_scalar_left q' F' R' S' (entry A' M1') _ _ pos).eqTrans
          ((scalar_right_congr q' F' (entry A' M1')
              (coeff_scalar_right q' F' R' S' (entry B' m) _ _ pos hF)).eqTrans
            ((scale_mul q' F' (entry A' M1') (entry B' m) _ pos).eqTrans
              (scalar_right_congr q' F' (entry A' M1' * entry B' m)
                (coeff_power_add q' F' R' S' W' M1' m hq hF hR).eqSymm)))
      exact hT1.eqTrans hT2.eqSymm
    have hRHSsplit : Δ ⊢[PRAAx] packedEval q' F' R' S' W' (succ m) B' ≐
        coeffAdd q' F' (packedEval q' F' R' S' W' m B')
          (coeffScale q' F' (entry B' m) (coeffPower q' F' R' S' W' m)) :=
      (coeff_sum_succ packedEvalTerm q' F' m (crossData q' F' R' S' W' B' zero)).eqTrans
        (sum_congr q' F' (.eqRefl _) (monic_eval_term q' F' R' S' W' B' m))
    refine hSplit.eqTrans ((sum_congr q' F' (hPref.eqTrans ih) hTopTerm).eqTrans ?_)
    exact (mul_add_vec q' F' R' S'
        (coeffScale q' F' (entry A' M1') (coeffPower q' F' R' S' W' M1'))
        (packedEval q' F' R' S' W' m B')
        (coeffScale q' F' (entry B' m) (coeffPower q' F' R' S' W' m)) pos).eqSymm.eqTrans
      (mul_pair_congr q' F' R' S' (.eqRefl _) hRHSsplit.eqSymm)

omit [UnitalCoefficients] in
/-- Packed evaluation homomorphism for scalar polynomial multiplication:
`packedEval W (M1 + M2) (scalarPolyMul M1 M2 A B) = (packedEval W M1 A) · (packedEval W M2 B)`. -/
theorem packed_eval_scalarPolyMul (q F R S W M1 M2 A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedEval q F R S W (M1 + M2) (scalarPolyMul M1 M2 A B) ≐
      coeffMul q F R S (packedEval q F R S W M1 A) (packedEval q F R S W M2 B) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct M1 using [subst_packedEval, subst_scalarPolyMul, subst_coeffMul]
  · have hZ : Γ ⊢[PRAAx] zero + M2 ≐ M2 := by ipra_ring
    ipra_rw [hZ] using [subst_packedEval]
    have hLHS : Γ ⊢[PRAAx] packedEval q F R S W M2 (scalarPolyMul zero M2 A B) ≐ coeffZero q F := by
      refine packed_eval_zero q F R S W M2 (scalarPolyMul zero M2 A B) pos ?_
      ipra_enter [hk] using [subst_entry, subst_scalarPolyMul]
      ipra_scope k sh Δ shifting [M2, A, B]
      have hk0 : Δ ⊢[PRAAx] lt k (zero + M2') := by
        simpa [k, M2', Syn.shift] using lt_congr (.eqRefl (var 0)) (zero_add _).eqSymm hk
      exact (scalarPolyMul_at zero M2' A' B' k hk0).eqTrans
        (sum_zero scalarPolyTerm _)
    have hRHS : Γ ⊢[PRAAx] coeffMul q F R S
        (packedEval q F R S W zero A) (packedEval q F R S W M2 B) ≐ coeffZero q F :=
      (mul_pair_congr q F R S (coeff_sum_zero packedEvalTerm q F _) (.eqRefl _)).eqTrans
        (empty_left_product q F R S _)
    exact hLHS.eqTrans hRHS.eqSymm
  · ipra_step [ih] with [hq, hF, hR, pos] using
      [subst_packedEval, subst_scalarPolyMul, subst_coeffMul, pw]
    ipra_scope m sh Δ shifting [q, F, R, S, W, M2, A, B]
    have hBound : Δ ⊢[PRAAx] succ m + M2' ≐ succ (m + M2') := by ipra_ring
    ipra_rw [hBound] using [subst_packedEval]
    have hSplit : Δ ⊢[PRAAx] packedEval q' F' R' S' W' (succ (m + M2'))
          (scalarPolyMul (succ m) M2' A' B') ≐
        coeffAdd q' F'
          (packedEval q' F' R' S' W' (m + M2') (scalarPolyMul (succ m) M2' A' B'))
          (coeffScale q' F' (entry (scalarPolyMul (succ m) M2' A' B') (m + M2'))
            (coeffPower q' F' R' S' W' (m + M2'))) :=
      (coeff_sum_succ packedEvalTerm q' F' (m + M2')
          (crossData q' F' R' S' W' (scalarPolyMul (succ m) M2' A' B') zero)).eqTrans
        (sum_congr q' F' (.eqRefl _) (monic_eval_term q' F' R' S' W' _ (m + M2')))
    have hTopZero : Δ ⊢[PRAAx]
        coeffScale q' F' (entry (scalarPolyMul (succ m) M2' A' B') (m + M2'))
          (coeffPower q' F' R' S' W' (m + M2')) ≐ coeffZero q' F' := by
      have hlt_top : Δ ⊢[PRAAx] lt (m + M2') (succ m + M2') :=
        le_congr (.eqRefl _) hBound.eqSymm (le_refl (succ (m + M2')))
      have hCoeffZero : Δ ⊢[PRAAx] entry (scalarPolyMul (succ m) M2' A' B') (m + M2') ≐ zero := by
        refine (scalarPolyMul_at (succ m) M2' A' B' (m + M2') hlt_top).eqTrans ?_
        refine sum_zero_of_bounded scalarPolyTerm (scalarPolyData M2' (m + M2') A' B') (succ m) ?_
        ipra_enter [hi] using [subst_scalarPolyData]
        ipra_scope i sh2 Δ2 shifting [m2 := m, M2'' := M2', A2 := A', B2 := B']
        have him : Δ2 ⊢[PRAAx] le i m2 := (succ_monus_succ i m2).eqSymm.eqTrans hi
        have hsum_eq : Δ2 ⊢[PRAAx] m2 + M2'' ≐ i + (monus m2 i + M2'') :=
          (congrAdd (eq_add_of_le him) (.eqRefl M2'')).eqTrans (by ipra_ring)
        have hsub_eq : Δ2 ⊢[PRAAx] monus (m2 + M2'') i ≐ monus m2 i + M2'' :=
          (congrMonus hsum_eq (.eqRefl i)).eqTrans (add_monus' (monus m2 i + M2'') i)
        have hge : Δ2 ⊢[PRAAx] le M2'' (monus (m2 + M2'') i) :=
          le_congr (.eqRefl M2'') hsub_eq.eqSymm (le_add_left M2'' (monus m2 i))
        exact scalarPolyTerm_zero_of_ge i M2'' (m2 + M2'') A2 B2 hge
      refine ModularCoefficients.coeff_scale_dvd _ _ _ _ pos ?_
      exact (congrAp2 remF hCoeffZero (.eqRefl _)).eqTrans (rem_zero _)
    have hPrefAdd : Δ ⊢[PRAAx]
        packedEval q' F' R' S' W' (m + M2') (scalarPolyMul (succ m) M2' A' B') ≐
        coeffAdd q' F'
          (packedEval q' F' R' S' W' (m + M2') (scalarPolyMul m M2' A' B'))
          (sliceEvalSum q' F' R' S' W' m M2' (m + M2') A' B') := by
      refine fold_add packedEvalTerm sliceEvalBody packedEvalTerm q' F' (m + M2')
        (crossData q' F' R' S' W' (scalarPolyMul m M2' A' B') zero)
        (sliceEvalData q' F' R' S' W' m M2' A' B')
        (crossData q' F' R' S' W' (scalarPolyMul (succ m) M2' A' B') zero) pos ?_
      ipra_enter [hk] with [pos] using [subst_crossData, subst_sliceEvalData]
      ipra_scope k sh2 Δ2 shifting
        [q2 := q', F2 := F', R2 := R', S2 := S', W2 := W', m2 := m, M2'' := M2', A2 := A', B2 := B']
      have pos2 : Δ2 ⊢[PRAAx] le one q2 := by
        simpa [Δ2, Δ, q2, q', Syn.shift, Fm.shift] using pos
      have hk2 : Δ2 ⊢[PRAAx] lt k (succ m2 + M2'') :=
        le_trans hk (le_congr (.eqRefl _) (by ipra_ring : Δ2 ⊢[PRAAx] succ (m2 + M2'') ≐ succ m2 + M2'')
          (le_succ_self (m2 + M2'')))
      have hEntry : Δ2 ⊢[PRAAx] entry (scalarPolyMul (succ m2) M2'' A2 B2) k ≐
          entry (scalarPolyMul m2 M2'' A2 B2) k +
            inst2 scalarPolyTerm m2 (scalarPolyData M2'' k A2 B2) :=
        (scalarPolyMul_at (succ m2) M2'' A2 B2 k hk2).eqTrans
          ((sum_succ' scalarPolyTerm m2 (scalarPolyData M2'' k A2 B2)).eqTrans
            (congrAdd (scalarPolyMul_at m2 M2'' A2 B2 k hk).eqSymm (.eqRefl _)))
      refine (monic_eval_term q2 F2 R2 S2 W2 _ k).eqTrans ?_
      refine ((coeff_scale_congr_scalar q2 F2 _ hEntry).eqTrans
          (scalar_add_vec q2 F2 _ _ _ pos2)).eqTrans ?_
      exact sum_congr q2 F2
        (monic_eval_term q2 F2 R2 S2 W2 _ k).eqSymm
        (sliceEvalBody_at q2 F2 R2 S2 W2 m2 M2'' A2 B2 k).eqSymm
    have hRHSsplit : Δ ⊢[PRAAx] packedEval q' F' R' S' W' (succ m) A' ≐
        coeffAdd q' F' (packedEval q' F' R' S' W' m A')
          (coeffScale q' F' (entry A' m) (coeffPower q' F' R' S' W' m)) :=
      (coeff_sum_succ packedEvalTerm q' F' m (crossData q' F' R' S' W' A' zero)).eqTrans
        (sum_congr q' F' (.eqRefl _) (monic_eval_term q' F' R' S' W' A' m))
    have hDropped : Δ ⊢[PRAAx] packedEval q' F' R' S' W' (succ (m + M2'))
          (scalarPolyMul (succ m) M2' A' B') ≐
        coeffAdd q' F'
          (packedEval q' F' R' S' W' (m + M2') (scalarPolyMul m M2' A' B'))
          (sliceEvalSum q' F' R' S' W' m M2' (m + M2') A' B') :=
      hSplit.eqTrans
        ((sum_congr q' F' (.eqRefl _) hTopZero).eqTrans
          ((coeff_add_zero_of_red q' F' _ pos
              (monic_eval_reduced q' F' R' S' W' (m + M2') _ pos)).eqTrans hPrefAdd))
    refine hDropped.eqTrans ?_
    refine (sum_congr q' F' ih (scalar_poly_slice_eval q' F' R' S' W' m M2' A' B' hq hF hR)).eqTrans ?_
    exact (add_mul_vec q' F' R' S'
        (packedEval q' F' R' S' W' m A')
        (coeffScale q' F' (entry A' m) (coeffPower q' F' R' S' W' m))
        (packedEval q' F' R' S' W' M2' B') pos).eqSymm.eqTrans
      (mul_pair_congr q' F' R' S' hRHSsplit.eqSymm (.eqRefl _))

omit [UnitalCoefficients] in
/-- Modulo a polynomial `Fpoly` vanishing at `W` (`Fpoly(W) = 0`), any polynomial `G` congruent to
`Rem` modulo `Fpoly` (`G_k ≡ (Fpoly · Q)_k + Rem_k (mod q)`) satisfies `G(W) = Rem(W)`. -/
theorem packed_eval_mod_root (q F R S W M1 M2 Fpoly Q G Rem : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hW : Γ ⊢[PRAAx] packedEval q F R S W M1 Fpoly ≐ coeffZero q F)
    (hcong : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (M1 + M2)) ⟶
      entry (Syn.shift G) (var 0) ≐
        rem (entry (Syn.shift (scalarPolyMul M1 M2 Fpoly Q)) (var 0) +
          entry (Syn.shift Rem) (var 0)) (Syn.shift q))) :
    Γ ⊢[PRAAx] packedEval q F R S W (M1 + M2) G ≐
      packedEval q F R S W (M1 + M2) Rem := by
  have pos := le_trans Common.one_le_two hq
  have hAdd := packed_eval_add q F R S W (M1 + M2) (scalarPolyMul M1 M2 Fpoly Q) Rem G pos hcong
  have hMulZero : Γ ⊢[PRAAx]
      packedEval q F R S W (M1 + M2) (scalarPolyMul M1 M2 Fpoly Q) ≐ coeffZero q F :=
    (packed_eval_scalarPolyMul q F R S W M1 M2 Fpoly Q hq hF hR).eqTrans
      ((mul_pair_congr q F R S hW (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  exact hAdd.eqTrans ((sum_congr q F hMulZero (.eqRefl _)).eqTrans
    (coeff_zero_add_of_red q F _ pos (monic_eval_reduced q F R S W (M1 + M2) Rem pos)))

omit [ModularCoefficients] in
/-- Transporting an `H`-th root of unity (`w^H = 1`, `H ≥ 1`) along any `coeffHom`. -/
theorem hom_push_root_of_unity (φ : PTm 2) (q F R S q' F' R' S' x H w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hH : Γ ⊢[PRAAx] le one H)
    (hw_red : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hw_pow : Γ ⊢[PRAAx] coeffPower q F R S w H ≐ coeffUnit q F R S) :
    let w' := inst2 φ w x
    let unit' := coeffUnit q' F' R' S'
    Γ ⊢[PRAAx] coeffScale q' F' one w' ≐ w' ⋏
      coeffPower q' F' R' S' w' H ≐ unit' ⋏
      coeffMul q' F' R' S' w' (coeffPower q' F' R' S' w' (pred H)) ≐ unit' := by
  intro w' unit'
  have pos' := le_trans Common.one_le_two hq'
  have hRed' : Γ ⊢[PRAAx] coeffScale q' F' one w' ≐ w' :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x w hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hw_red (.eqRefl x))
  have hPow' : Γ ⊢[PRAAx] coeffPower q' F' R' S' w' H ≐ unit' :=
    (coeff_map_power φ q F R S q' F' R' S' x w H hom).eqSymm.eqTrans
      ((congrInst2 φ hw_pow (.eqRefl x)).eqTrans hom.andE₂.andE₁)
  have hH_succ : Γ ⊢[PRAAx] H ≐ succ (pred H) := Common.pos_of_one_le hH
  have hMul' : Γ ⊢[PRAAx] coeffMul q' F' R' S' w' (coeffPower q' F' R' S' w' (pred H)) ≐ unit' :=
    (coeff_mul_comm q' F' R' S' w' (coeffPower q' F' R' S' w' (pred H)) pos' hF').eqTrans
      ((coeff_power_succ q' F' R' S' w' (pred H)).eqSymm.eqTrans
        ((coeff_power_congr q' F' R' S' (.eqRefl w') hH_succ.eqSymm).eqTrans hPow'))
  exact .andI hRed' (.andI hPow' hMul')

/-- Transporting a separated-power inverse `(w^j - 1) · T = 1` along any `coeffHom`. -/
theorem hom_push_root_of_unity_separated (φ : PTm 2) (q F R S q' F' R' S' x w j T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hT_red : Γ ⊢[PRAAx] coeffScale q F one T ≐ T)
    (hSep : Γ ⊢[PRAAx] coeffMul q F R S (coeffSub q F (coeffPower q F R S w j) (coeffUnit q F R S)) T ≐
      coeffUnit q F R S) :
    let w' := inst2 φ w x
    let T' := inst2 φ T x
    let unit' := coeffUnit q' F' R' S'
    Γ ⊢[PRAAx] coeffScale q' F' one T' ≐ T' ⋏
      coeffMul q' F' R' S' (coeffSub q' F' (coeffPower q' F' R' S' w' j) unit') T' ≐ unit' := by
  intro w' T' unit'
  have hT'_red : Γ ⊢[PRAAx] coeffScale q' F' one T' ≐ T' :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x T hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hT_red (.eqRefl x))
  have hSub' : Γ ⊢[PRAAx] coeffSub q' F' (coeffPower q' F' R' S' w' j) unit' ≐
      inst2 φ (coeffSub q F (coeffPower q F R S w j) (coeffUnit q F R S)) x :=
    (coeffSub_congr q' F'
        (coeff_map_power φ q F R S q' F' R' S' x w j hom).eqSymm hom.andE₂.andE₁.eqSymm).eqTrans
      (coeff_map_sub φ q F R S q' F' R' S' x _ _ hq hF hR hq' hF' hR' hom).eqSymm
  have hMul' : Γ ⊢[PRAAx]
      coeffMul q' F' R' S' (coeffSub q' F' (coeffPower q' F' R' S' w' j) unit') T' ≐ unit' :=
    (mul_pair_congr q' F' R' S' hSub' (.eqRefl T')).eqTrans
      ((coeff_map_mul φ q F R S q' F' R' S' x _ T hom).eqSymm.eqTrans
        ((congrInst2 φ hSep (.eqRefl x)).eqTrans hom.andE₂.andE₁))
  exact .andI hT'_red hMul'

/-- Pushing the `p`-adic Teichmüller / `H`-th root of unity lift into any ramified tower or
target coefficient algebra via a `coeffHom`, avoiding redundant tower Newton iterations. -/
theorem tower_root_of_unity_via_hom (φ : PTm 2)
    (p k F R S q' F' R' S' x H H_inv w0 a0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) F R S q' F' R' S' x)
    (hH : Γ ⊢[PRAAx] le one H)
    (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hw0_pow : Γ ⊢[PRAAx] coeffPower (pw p k) F R S w0 H ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffScale (pw p k) F p a0)) :
    let q := pw p k
    let unit := coeffUnit q F R S
    let unit' := coeffUnit q' F' R' S'
    let z := coeffScale q F p unit
    let a0' := coeffScale q F one a0
    let b_H := coeffNeg q F (coeffScale q F (quo (H * H_inv) p) unit)
    let u0 := coeffScale q F H_inv w0
    let b0 := coeffSub q F b_H (coeffScale q F (H * H_inv) a0')
    let W := nthRootIter q F R S unit H w0 u0 k
    let WitC := nthRootWitC q F R S unit H z w0 u0 a0' b0 k
    let w0' := inst2 φ w0 x
    let u0' := coeffScale q' F' H_inv w0'
    let W' := nthRootIter q' F' R' S' unit' H w0' u0' k
    Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ W x) ≐ inst2 φ W x ⋏
      coeffPower q' F' R' S' (inst2 φ W x) H ≐ unit' ⋏
      coeffMul q' F' R' S' (inst2 φ W x) (coeffPower q' F' R' S' (inst2 φ W x) (pred H)) ≐ unit' ⋏
      inst2 φ W x ≐ coeffAdd q' F' w0' (coeffScale q' F' p (inst2 φ WitC x)) ⋏
      inst2 φ W x ≐ W' := by
  intro q unit unit' z a0' b_H u0 b0 W WitC w0' u0' W'
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have hLift := padic_root_of_unity p k F R S H H_inv w0 a0 hp hk hF hR hH hHinv hw0 hw0_pow
  have hPush := hom_push_root_of_unity φ q F R S q' F' R' S' x H W hq hF hR hq' hF' hR' hom hH
    hLift.andE₁ hLift.andE₂.andE₁
  have hCong : Γ ⊢[PRAAx] inst2 φ W x ≐ coeffAdd q' F' w0' (coeffScale q' F' p (inst2 φ WitC x)) :=
    (congrInst2 φ hLift.andE₂.andE₂.andE₂ (.eqRefl x)).eqTrans
      ((coeff_map_add φ q F R S q' F' R' S' x w0 (coeffScale q F p WitC) hom).eqTrans
        (sum_congr q' F' (.eqRefl w0')
          (coeff_map_scale_of_hom φ q F R S q' F' R' S' x p WitC hq hF hR hq' hF' hR' hom)))
  have hUnitHom : Γ ⊢[PRAAx] inst2 φ unit x ≐ unit' := hom.andE₂.andE₁
  have hU0Hom : Γ ⊢[PRAAx] inst2 φ u0 x ≐ u0' :=
    coeff_map_scale_of_hom φ q F R S q' F' R' S' x H_inv w0 hq hF hR hq' hF' hR' hom
  have hSwap : Γ ⊢[PRAAx] nthRootIter q' F' R' S' (inst2 φ unit x) H w0' (inst2 φ u0 x) k ≐ W' := by
    ipra_rw [hUnitHom, hU0Hom] using [subst_nthRootIter]
  have hDirect : Γ ⊢[PRAAx] inst2 φ W x ≐ W' :=
    (coeff_map_nthRootIter φ q F R S q' F' R' S' x unit H w0 u0 k hq hF hR hq' hF' hR' hom).eqTrans
      hSwap
  exact .andI hPush.andE₁ (.andI hPush.andE₂.andE₁ (.andI hPush.andE₂.andE₂ (.andI hCong hDirect)))

end TowerUnramifiedLift

