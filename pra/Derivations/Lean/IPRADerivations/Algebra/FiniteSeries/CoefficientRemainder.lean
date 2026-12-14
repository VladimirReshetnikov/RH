import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # The first-order expansion of a coefficient power

A single primitive recursion computes the factor of the square of
the error. At the modulus the linear term vanishes, so the same
recursion witnesses the improvement in the order of the error. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def start : PTm 1 :=
  let a := fstT (fstT (var 0))
  coeffZero (fstT a) (sndT a)

private def step : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  let m := coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
  let add := coeffAdd (fstT a) (sndT a)
  add (m (var 1) (add (fstT c) (sndT c))) (coeffScale (fstT a) (sndT a) (var 0) (fstT c))

def coeffRemainder (q F R S V i : PTm n) :=
  ap2 (rec2 start step) i (productData q F R S (coeffUnit q F R S) V)
omit [Coefficients] in
ipra_subst coeffRemainder [subst_ap2,subst_productData,subst_coeffUnit]

theorem coeff_remainder_zero (q F R S V : PTm n) :
    Γ ⊢[PRAAx] coeffRemainder q F R S V zero ≐ coeffZero q F := by
  refine (rec2_zero start step _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (productData q F R S (coeffUnit q F R S) V) ≐ _
  ipra_eval [inst1,start,productData,subst_coeffZero]

theorem coeff_remainder_succ (q F R S V i : PTm n) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffRemainder q F R S V (succ i) ≐
      coeffAdd q F (coeffMul q F R S (coeffRemainder q F R S V i) (coeffAdd q F U V))
        (coeffScale q F i U) := by
  dsimp only
  refine (rec2_succ start step i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step i (coeffRemainder q F R S V i)
    (productData q F R S (coeffUnit q F R S) V) ≐ _
  ipra_eval [step,productData,subst_coeffZero,subst_coeffAdd,subst_coeffMul,subst_coeffScale]

private theorem linear_succ (q F R S V i : PTm n)
    (pos : Γ ⊢[PRAAx] le one q)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    Γ ⊢[PRAAx] coeffAdd q F V (coeffScale q F i V) ≐ coeffScale q F (succ i) V := by
  have norm := (scalar_right_congr _ _ one fix.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans fix)
  ipra_rw [succ_eq_add_one] using [subst_coeffScale]
  exact (add_comm_vec _ _ _ _).eqTrans
    ((sum_congr _ _ (.eqRefl _) norm.eqSymm).eqTrans (scalar_add_vec _ _ _ _ _ pos).eqSymm)

private theorem linear_action (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    let U := coeffUnit q F R S
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (coeffScale q F i V) (coeffAdd q F U V) ≐
      coeffAdd q F (coeffScale q F i V) (mul (mul V V) (coeffScale q F i U)) := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  have right := (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fix
  refine (mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ ?_)
  · exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ right)
  · refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
      (Prf.eqTrans ?_ (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm)
    exact scalar_right_congr _ _ _ ((coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) right)).eqSymm

private theorem group_terms (q F U V A B C : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    let add := coeffAdd q F
    Γ ⊢[PRAAx] add (add U V) (add (add A B) C) ≐ add U (add (add V A) (add C B)) := by
  dsimp only
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  refine (sum_congr _ _ (.eqRefl _) (add_assoc_vec _ _ _ _ _ pos)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ pos).eqSymm.eqTrans
    (sum_congr _ _ (.eqRefl _) (add_comm_vec _ _ _ _))

private theorem linear_step (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    let U := coeffUnit q F R S
    let mul := coeffMul q F R S
    let add := coeffAdd q F
    let term := fun j => add U (add (coeffScale q F j V) (mul (mul V V) (coeffRemainder q F R S V j)))
    Γ ⊢[PRAAx] mul (term i) (add U V) ≐ term (succ i) := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  have head := (mul_add_vec _ _ _ _ _ _ _ pos).eqTrans
    (sum_congr _ _ (unit_square q F R S hq hF hR) fix)
  refine (add_mul_vec _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ head ((add_mul_vec _ _ _ _ _ _ _ pos).eqTrans
    (sum_congr _ _ (linear_action q F R S V i hq hF hR fix) (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)))).eqTrans ?_
  refine (group_terms _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  refine sum_congr _ _ (linear_succ _ _ _ _ _ _ pos fix) ?_
  exact (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_remainder_succ _ _ _ _ _ _).eqSymm)

variable [ModularCoefficients]

theorem coeff_linear_expansion (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    let U := coeffUnit q F R S
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F U V) i ≐
      coeffAdd q F U (coeffAdd q F (coeffScale q F i V) (mul (mul V V) (coeffRemainder q F R S V i))) := by
  dsimp only
  ipra_induct i using [subst_coeffPower,subst_coeffAdd,subst_coeffScale,subst_coeffMul,subst_coeffRemainder]
  · have pos := le_trans Common.one_le_two hq
    have cancel := ModularCoefficients.coeff_scale_dvd q F zero V pos (rem_zero _)
    have sq := unit_square q F R S hq hF hR
    refine (coeff_power_zero _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (sum_congr _ _ (.eqRefl _) ((sum_congr _ _ cancel
      ((mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_remainder_zero _ _ _ _ _)).eqTrans
        (empty_product _ _ _ _ _))).eqTrans (empty_add_empty _ _))).eqTrans ?_
    refine (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) sq.eqSymm).eqTrans ?_)
    exact (zero_add_product _ _ _ _ _ _ pos).eqTrans sq
  · ipra_step [ih] with [hq,hF,hR,fix] using [subst_coeffPower,subst_coeffAdd,subst_coeffScale,
      subst_coeffMul,subst_coeffUnit,subst_coeffRemainder,pw]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (linear_step _ _ _ _ _ _ hq hF hR fix)

theorem coeff_modulus_expansion (q F R S V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    let U := coeffUnit q F R S
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F U V) q ≐
      coeffAdd q F U (mul (mul V V) (coeffRemainder q F R S V q)) := by
  have pos := le_trans Common.one_le_two hq
  have cancel := ModularCoefficients.coeff_scale_dvd q F q V pos (dvd_self' (Common.pos_of_one_le pos))
  refine (coeff_linear_expansion q F R S V q hq hF hR fix).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  exact (sum_congr _ _ cancel (.eqRefl _)).eqTrans (zero_add_product _ _ _ _ _ _ pos)

#print axioms coeff_remainder_zero
#print axioms coeff_remainder_succ
#print axioms coeff_linear_expansion
#print axioms coeff_modulus_expansion

end LeanProofs.IPRA.Algebra.FiniteSeries
