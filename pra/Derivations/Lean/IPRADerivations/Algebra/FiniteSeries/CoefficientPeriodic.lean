import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # Periodic telescoping sums of modular coefficients

For a periodic sequence of tails the accumulated sum vanishes. We cancel
the common tail by adding its multiple by the predecessor of the modulus.
This requires only the starting tail to be fixed by scaling by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sum and its remaining tail reproduce the starting tail after reduction. -/
theorem fold_telescoping (f g : PTm 2) (p F t x y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ coeffAdd (Syn.shift p) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] coeffAdd p F (coeffSum f p F t x) (inst2 g t y) ≐
      coeffAdd p F (coeffZero p F) (inst2 g zero y) := by
  ipra_induct_upto t using [subst_coeffSum,subst_inst2,subst_coeffAdd,subst_coeffZero]
  · exact sum_congr _ _ (coeff_sum_zero _ _ _ _) (.eqRefl _)
  · ipra_step [ih,hi] with [hp] using [subst_coeffSum,subst_inst2,subst_coeffAdd,subst_coeffZero]
    refine (sum_congr _ _ (coeff_sum_succ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (add_assoc_vec _ _ _ _ _ hp).eqTrans (Prf.eqTrans ?_ ih)
    exact sum_congr _ _ (.eqRefl _) (step.allOpen.wk2.impE hi).eqSymm

variable [ModularCoefficients]

theorem coeff_add_inverse (p F A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] coeffScale p F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd p F A (coeffScale p F (pred p) A) ≐ coeffZero p F := by
  have e : Γ ⊢[PRAAx] one + pred p ≐ p :=
    (add_comm _ _).eqTrans ((succ_eq_add_one _).eqSymm.eqTrans (Common.pos_of_one_le hp).eqSymm)
  refine (sum_congr _ _ ha.eqSymm (.eqRefl _)).eqTrans ?_
  refine (scalar_add_vec p F one (pred p) A hp).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_coeffScale]
  exact ModularCoefficients.coeff_scale_dvd p F p A hp (dvd_self' (Common.pos_of_one_le hp))

/-- Cancel a common normalized summand, reducing both arbitrary codes by zero. -/
theorem coeff_cancel_right (p F A B C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] coeffScale p F one C ≐ C)
    (h : Γ ⊢[PRAAx] coeffAdd p F A C ≐ coeffAdd p F B C) :
    Γ ⊢[PRAAx] coeffAdd p F A (coeffZero p F) ≐ coeffAdd p F B (coeffZero p F) := by
  have inv := coeff_add_inverse p F C hp hc
  refine (sum_congr _ _ (.eqRefl _) inv.eqSymm).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ hp).eqSymm.eqTrans ?_
  refine (sum_congr _ _ h (.eqRefl _)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ hp).eqTrans (sum_congr _ _ (.eqRefl _) inv)

theorem fold_periodic (f g : PTm 2) (p F t x y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hstart : Γ ⊢[PRAAx] coeffScale p F one (inst2 g zero y) ≐ inst2 g zero y)
    (hperiod : Γ ⊢[PRAAx] inst2 g t y ≐ inst2 g zero y)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ coeffAdd (Syn.shift p) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] coeffSum f p F t x ≐ coeffZero p F := by
  have eq := (sum_congr p F (.eqRefl (coeffSum f p F t x)) hperiod.eqSymm).eqTrans
    (fold_telescoping f g p F t x y hp step)
  refine (empty_add_fold _ _ _ _ _ hp).eqSymm.eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (coeff_cancel_right _ _ _ _ _ hp hstart eq).eqTrans (empty_add_empty _ _)

/-- A product is automatically fixed by scaling by one. -/
theorem fold_periodic_product (f g : PTm 2) (p F R S t x y A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hstart : Γ ⊢[PRAAx] inst2 g zero y ≐ coeffMul p F R S A B)
    (hperiod : Γ ⊢[PRAAx] inst2 g t y ≐ inst2 g zero y)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ coeffAdd (Syn.shift p) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] coeffSum f p F t x ≐ coeffZero p F := by
  have norm := (scalar_right_congr p F one hstart).eqTrans
    ((one_product _ _ _ _ _ _ hp).eqTrans hstart.eqSymm)
  exact fold_periodic f g p F t x y hp norm hperiod step

#print axioms fold_telescoping
#print axioms coeff_add_inverse
#print axioms coeff_cancel_right
#print axioms fold_periodic
#print axioms fold_periodic_product

end LeanProofs.IPRA.Algebra.FiniteSeries
