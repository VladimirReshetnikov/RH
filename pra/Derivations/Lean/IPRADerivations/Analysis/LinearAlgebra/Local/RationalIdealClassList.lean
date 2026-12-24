import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassIndex

/-! # One bounded address per homothety class of full ideals

Keep exactly the admitted addresses that are fixed by the class
index. The mask enforces its own range bound, so it can be tested on
any natural number. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit band_iff)
open RationalIntegralAdjugate (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B i j : PTm n}

def classBit (E e d D j : PTm n) :=
  idealBit E d D j * eqb (classIndex E e d D (classBasis d D j)) j

ipra_subst classBit [subst_idealBit,subst_eqb,subst_classIndex,subst_classBasis]

theorem classBit_cases (E e d D j : PTm n) : Γ ⊢[PRAAx] Bit (classBit E e d D j) :=
  band_bit (idealBit_cases E d D j) (Common.eqb_zero_or_one _ _)

theorem classBit_spec (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    Γ ⊢[PRAAx] (idealBit E d D j ≐ one) ⋏ (classIndex E e d D (classBasis d D j) ≐ j) := by
  have h := (band_iff (idealBit_cases E d D j)
    (Common.eqb_zero_or_one (classIndex E e d D (classBasis d D j)) j)).iffMp hit
  exact .andI h.andE₁ (Common.eq_of_eqb h.andE₂)

theorem class_entry (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let B := classBasis d D j
    Γ ⊢[PRAAx] lt j (classLimit d D) ⋏ fullIdeal E B d ⋏ le (weight B d) (classBound d D) := by
  have h := classBit_spec hit
  have b := fullIdeal_of_entry h.andE₁
  have bound := lt_congr h.andE₂ (.eqRefl _) (classIndex_spec ord b).andE₁
  exact .andI bound (.andI b (ideal_entry h.andE₁).andE₂.andE₂.andE₂)

theorem class_list (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) :
    let j := classIndex E e d D A
    Γ ⊢[PRAAx] lt j (classLimit d D) ⋏ (classBit E e d D j ≐ one) ⋏
      (homothetyBit E e d D A (classBasis d D j) ≐ one) := by
  intro j
  have h := classIndex_spec ord a
  have hit := (band_iff (idealBit_cases E d D j)
    (Common.eqb_zero_or_one (classIndex E e d D (classBasis d D j)) j)).iffMpr
      (.andI h.andE₂.andE₁ (eqb_of_eq (classIndex_fixed ord a)))
  exact .andI h.andE₁ (.andI hit h.andE₂.andE₂)

theorem classIndex_of_classBit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one)
    (h : Γ ⊢[PRAAx] homothetyBit E e d D A (classBasis d D j) ≐ one) :
    Γ ⊢[PRAAx] classIndex E e d D A ≐ j := by
  have k := classBit_spec hit
  exact (classIndex_eq ord a (fullIdeal_of_entry k.andE₁) h).eqTrans k.andE₂

theorem class_unique (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hi : Γ ⊢[PRAAx] classBit E e d D i ≐ one) (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one)
    (h : Γ ⊢[PRAAx] homothetyBit E e d D (classBasis d D i) (classBasis d D j) ≐ one) :
    Γ ⊢[PRAAx] i ≐ j := by
  have k := classBit_spec hi
  exact k.andE₂.eqSymm.eqTrans (classIndex_of_classBit ord (fullIdeal_of_entry k.andE₁) hj h)

#print axioms subst_classBit
#print axioms classBit_cases
#print axioms classBit_spec
#print axioms class_entry
#print axioms class_list
#print axioms classIndex_of_classBit
#print axioms class_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
