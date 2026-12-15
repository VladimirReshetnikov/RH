import IPRADerivations.Algebra.FiniteSeries.LinearBasis
import IPRADerivations.Algebra.FiniteSeries.ShiftedOdd
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareImage
import IPRADerivations.Core.Parity

/-! # Linearity on the two parts of a quadratic extension

A retraction is linear on the image of the base. The same identity
holds on Y times the image if this entire summand maps to zero.
For X ↦ 1 + Y², these two cases cover every power of Y. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_mul_image (f j : PTm 2) (q F R S J r s x y V A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q F x y)
    (hv : Γ ⊢[PRAAx] coeffScale q F one V ≐ V) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (inst2 f V x) A := by
  unfold linearMul
  refine (congrInst2 j (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm (.eqRefl _)).eqTrans ?_
  exact (coeff_retraction_at _ _ _ _ _ _ _ ret (one_product _ _ _ _ _ _ hq)).eqTrans
    (mul_pair_congr _ _ _ _ (coeff_retraction_at _ _ _ _ _ _ _ ret hv).eqSymm (.eqRefl _))

def killsImage (f j : PTm 2) (q F J r s x y Y : PTm n) :=
  Fm.all (coeffScale (Syn.shift q) (Syn.shift F) one (var 0) ≐ var 0 ⟶
    inst2 j (coeffMul (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s)
      (Syn.shift Y) (inst2 f (var 0) (Syn.shift x))) (Syn.shift y) ≐
    coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst killsImage [subst_inst2,subst_coeffScale,subst_coeffMul,subst_coeffZero,
  Syn.subst_shift,Syn.shift_subst]

theorem kills_image_at (f j : PTm 2) (q F J r s x y Y V : PTm n)
    (kill : Γ ⊢[PRAAx] killsImage f j q F J r s x y Y)
    (hv : Γ ⊢[PRAAx] coeffScale q F one V ≐ V) :
    Γ ⊢[PRAAx] inst2 j (coeffMul q J r s Y (inst2 f V x)) y ≐ coeffZero q F := by
  ipra_elim kill at V with [hv] using [killsImage,subst_inst2,subst_coeffScale,subst_coeffMul,subst_coeffZero]

theorem linear_mul_killed_image (f j : PTm 2) (q F R S J r s x y Y V A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (kill : Γ ⊢[PRAAx] killsImage f j q F J r s x y Y)
    (hv : Γ ⊢[PRAAx] coeffScale q F one V ≐ V) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffMul q J r s Y (inst2 f V x)) A := by
  unfold linearMul
  have norm := one_product q F R S V A (le_trans Common.one_le_two hq)
  refine (congrInst2 j ((coeff_mul_assoc _ _ _ _ _ _ _ hq hJ hr).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm))
    (.eqRefl _)).eqTrans ?_
  refine (kills_image_at _ _ _ _ _ _ _ _ _ _ _ kill norm).eqTrans ?_
  exact (empty_left_product _ _ _ _ _).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (kills_image_at _ _ _ _ _ _ _ _ _ _ _ kill hv).eqSymm (.eqRefl _))

/-- Linearity on the powers only needs Y² in the image, together with
retraction on the image and vanishing on its multiples by Y. -/
theorem linear_mul_square_image (f j : PTm 2) (q F R S J r s U Y x y i A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f U x ≐ coeffPower q J r s Y two)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q F x y)
    (kill : Γ ⊢[PRAAx] killsImage f j q F J r s x y Y) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffPower q J r s Y i) A := by
  have pos := le_trans Common.one_le_two hq
  have hv := one_fixes_power q F R S U (half i) hq hF hR
  have even := (coeff_map_power f q F R S q J r s x U (half i) hom).eqTrans
    ((coeff_power_congr _ _ _ _ hx (.eqRefl _)).eqTrans (coeff_power_mul _ _ _ _ _ _ _ hq hJ hr).eqSymm)
  ipra_cases (even_or_odd i) as [e,o] with [pos,hq,hJ,hr,hom,ret,kill,hv,even]
  · refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _
      ((coeff_power_congr _ _ _ _ (.eqRefl _) e).eqTrans even.eqSymm) ?_
    exact linear_mul_image _ _ _ _ _ _ _ _ _ _ _ _ _ pos hom ret hv
  · have odd := (odd_power_product q J r s Y (half i) pos hJ).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) even.eqSymm)
    refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _
      ((coeff_power_congr _ _ _ _ (.eqRefl _) o).eqTrans odd) ?_
    exact linear_mul_killed_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hJ hr hom kill hv

variable [ModularCoefficients]

theorem linear_mul_shifted_power (f j : PTm 2) (q F R S J r s X Y x y i A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f X x ≐ shiftedSquare q J r s Y)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q F x y)
    (kill : Γ ⊢[PRAAx] killsImage f j q F J r s x y Y) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffPower q J r s Y i) A :=
  linear_mul_square_image f j q F R S J r s _ Y x y i A hq hF hR hJ hr hom
    (map_shifted_minus_one f q F R S J r s X Y x hq hF hR hJ hr hom hx) ret kill

#print axioms linear_mul_image
#print axioms kills_image_at
#print axioms linear_mul_killed_image
#print axioms linear_mul_square_image
#print axioms linear_mul_shifted_power

end LeanProofs.IPRA.Algebra.FiniteSeries
