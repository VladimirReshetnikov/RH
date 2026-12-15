import IPRADerivations.Algebra.FiniteSeries.MonicFactorization

/-! # Cancel X^b at the cost of p when X^N = pU and UV = 1

Multiply by the complementary power and the inverse of U. The
conclusion uses normalized scalar multiples, so the input vectors
may have arbitrary codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients

variable [Coefficients] [MonicCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem complementary_action (q p D N b R S X U V H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hb : Γ ⊢[PRAAx] le b N)
    (root : Γ ⊢[PRAAx] coeffPower q D R S X N ≐ coeffScale q D p U)
    (inv : Γ ⊢[PRAAx] coeffMul q D R S U V ≐ coeffUnit q D R S) :
    let C := coeffPower q D R S X b
    let K := periodScale q D R S N b X V (coeffUnit q D R S)
    Γ ⊢[PRAAx] coeffMul q D R S K (coeffMul q D R S C H) ≐ coeffScale q D p H := by
  intro C K
  have pos := le_trans Common.one_le_two hq
  have factor : Γ ⊢[PRAAx] coeffMul q D R S K C ≐
      coeffScale q D p (coeffUnit q D R S) :=
    (coeff_mul_comm q D R S K C pos hD).eqTrans
      (period_scale q D R S p N b _ U V _ hq hD hR hb root inv).eqSymm
  refine (coeff_mul_assoc q D R S K C H hq hD hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ factor (.eqRefl H)).eqTrans ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [monic_unit_action _ _ _ _ _ hq hD hR,scale_mul _ _ _ _ _ pos,
    Common.mul_one_right] using [subst_coeffScale]

theorem replace_parameter_factor (q p D N b R S X U V c A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hb : Γ ⊢[PRAAx] le b N)
    (root : Γ ⊢[PRAAx] coeffPower q D R S X N ≐ coeffScale q D p U)
    (inv : Γ ⊢[PRAAx] coeffMul q D R S U V ≐ coeffUnit q D R S)
    (eq : let C := coeffPower q D R S X b
      Γ ⊢[PRAAx] coeffScale q D c (coeffMul q D R S C A) ≐
        coeffScale q D c (coeffMul q D R S C B)) :
    Γ ⊢[PRAAx] coeffScale q D (c*p) A ≐ coeffScale q D (c*p) B := by
  let K := periodScale q D R S N b X V (coeffUnit q D R S)
  have pos := le_trans Common.one_le_two hq
  have act (H : PTm n) : Γ ⊢[PRAAx] coeffMul q D R S K
      (coeffScale q D c (coeffMul q D R S (coeffPower q D R S X b) H)) ≐
      coeffScale q D (c*p) H :=
    (coeff_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans
      ((scalar_right_congr q D c (complementary_action q p D N b R S X U V H hq hD hR hb root inv)).eqTrans
        (scale_mul _ _ _ _ _ pos))
  exact (act A).eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl K) eq).eqTrans (act B))

theorem replace_generator_factor (q p D b R S X U V c A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hb : Γ ⊢[PRAAx] le b D)
    (root : Γ ⊢[PRAAx] coeffPower q D R S X D ≐ coeffScale q D p U)
    (inv : Γ ⊢[PRAAx] coeffMul q D R S U V ≐ coeffUnit q D R S)
    (eq : let C := coeffPower q D R S X b
      Γ ⊢[PRAAx] coeffScale q D c (coeffMul q D R S C A) ≐
        coeffScale q D c (coeffMul q D R S C B)) :
    Γ ⊢[PRAAx] coeffScale q D (c*p) A ≐ coeffScale q D (c*p) B :=
  replace_parameter_factor q p D D b R S X U V c A B hq hD hR hb root inv eq

#print axioms replace_generator_factor
#print axioms complementary_action
#print axioms replace_parameter_factor

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
