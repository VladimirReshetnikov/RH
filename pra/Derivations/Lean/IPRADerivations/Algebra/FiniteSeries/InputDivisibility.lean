import IPRADerivations.Algebra.FiniteSeries.CoefficientTest

/-! # Divisibility at complementary powers of the modulus

Multiplication by the complementary power detects the required
zero in the original packet. This also handles the two endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem coeff_complement_zero (p k F v A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hv : Γ ⊢[PRAAx] le v k)
    (h : Γ ⊢[PRAAx] coeffDivisible (pw p k) F (pw p v) A) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p (monus k v)) A ≐ coeffZero (pw p k) F := by
  have pos := pw_one_le hp k
  have e := (congrAp2 powF (eq_add_of_le hv) (.eqRefl p)).eqTrans
    ((pw_add _ _ _).eqTrans (mul_comm _ _))
  unfold coeffDivisible at h
  ipra_obtain row := h with [pos,e] using [subst_coeffScale,subst_coeffZero,pw]
  refine (scalar_right_congr _ _ _ row).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [e.eqSymm] using [subst_coeffScale]
  exact ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (dvd_self' (Common.pos_of_one_le pos))

theorem coeff_top_relation (p k F v u A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (lo : Γ ⊢[PRAAx] le one v) (hi : Γ ⊢[PRAAx] le v k)
    (test : let q := pw p k
      Γ ⊢[PRAAx] coeffDivisible q F (pw p v)
        (coeffAdd q F A (coeffScale q F (pw p (pred v) * u) B))) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F (pw p (monus k v)) A)
      (coeffScale q F u (coeffScale q F (pw p (pred k)) B)) ≐ coeffZero q F := by
  intro q
  have pos := pw_one_le hp k
  have dec : Γ ⊢[PRAAx] pred k ≐ pred v + monus k v :=
    (congrPred ((eq_add_of_le hi).eqTrans ((congrAdd (Common.pos_of_one_le lo) (.eqRefl _)).eqTrans
      (succ_add _ _)))).eqTrans (pred_succ _)
  have prod : Γ ⊢[PRAAx] u * pw p (pred k) ≐ pw p (monus k v) * (pw p (pred v) * u) := by
    ipra_rw [(congrAp2 powF dec (.eqRefl p)).eqTrans (pw_add _ _ _)]
    ipra_ring
  have z := coeff_complement_zero p k F v _ hp hi test
  refine Prf.eqTrans ?_ z
  refine Prf.eqTrans ?_ (scalar_sum_vec _ _ _ _ _ pos).eqSymm
  refine sum_congr _ _ (.eqRefl _) ?_
  ipra_rw [scale_mul _ _ _ _ _ pos,scale_mul _ _ _ _ _ pos,prod] using [subst_coeffScale]

#print axioms coeff_complement_zero
#print axioms coeff_top_relation

end LeanProofs.IPRA.Algebra.FiniteSeries
