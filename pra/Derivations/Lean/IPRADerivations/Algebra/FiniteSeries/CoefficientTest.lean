import IPRADerivations.Algebra.FiniteSeries.JetDivisibility
import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # Detect a coefficient modulo p at precision p^k

Scaling by p^(k−1−m) eliminates the divisible input on the left.
The remaining copy of the input cancels against the test term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_top_of_divisible (p k F T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le one k)
    (hT : Γ ⊢[PRAAx] coeffDivisible (pw p k) F p T) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p (pred k)) T ≐ coeffZero (pw p k) F := by
  have pos := pw_one_le hp k
  have e := (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans (pw_succ _ _)
  unfold coeffDivisible at hT
  ipra_obtain row := hT with [pos,e] using [subst_coeffScale,subst_coeffZero,pw]
  refine (scalar_right_congr _ _ _ row).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [e.eqSymm] using [subst_coeffScale]
  exact ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (dvd_self' (Common.pos_of_one_le pos))

theorem coeff_row_of_gap (p k m F T A : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt m k)
    (hT : Γ ⊢[PRAAx] coeffDivisible (pw p k) F p T)
    (gap : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p m) T ≐ coeffAdd (pw p k) F
      (coeffScale (pw p k) F (pw p m) A) (coeffScale (pw p k) F p T)) :
    Γ ⊢[PRAAx] coeffZero (pw p k) F ≐ coeffAdd (pw p k) F
      (coeffScale (pw p k) F (pw p (pred k)) A)
      (coeffScale (pw p k) F (pw p (monus k m)) T) := by
  have pos := le_trans Common.one_le_two hp
  have hq := pw_one_le pos k
  have atTop := coeff_top_of_divisible p k F T pos (lt_of_le_of_lt (zero_le m) hm) hT
  let j := monus k (succ m)
  have dec : Γ ⊢[PRAAx] pred k ≐ j + m :=
    (congrPred ((eq_add_of_le hm).eqTrans (succ_add _ _))).eqTrans
      ((pred_succ _).eqTrans (add_comm _ _))
  have top := (congrAp2 powF dec (.eqRefl p)).eqTrans (pw_add _ _ _)
  have next := (congrAp2 powF (Common.monus_succ_of_lt hm) (.eqRefl p)).eqTrans (pw_succ _ _)
  have row := (scalar_right_congr _ _ (pw p j) gap).eqTrans (scalar_sum_vec _ _ _ _ _ hq)
  ipra_rw [scale_mul _ _ _ _ T hq,scale_mul _ _ _ _ A hq,scale_mul _ _ _ p T hq,
    top.eqSymm,next.eqSymm,atTop] at row using [subst_coeffScale,subst_coeffAdd]
  exact row

theorem coeff_test_of_gap (p k m F T A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt m k)
    (hT : Γ ⊢[PRAAx] coeffDivisible (pw p k) F p T)
    (gap : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p m) T ≐ coeffAdd (pw p k) F
      (coeffScale (pw p k) F (pw p m) A) (coeffScale (pw p k) F p T))
    (test : Γ ⊢[PRAAx] coeffAdd (pw p k) F (coeffScale (pw p k) F (pw p (monus k m)) T)
      (coeffScale (pw p k) F (pw p (pred k)) B) ≐ coeffZero (pw p k) F) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p (pred k)) A ≐ coeffScale (pw p k) F (pw p (pred k)) B := by
  have hq := pw_one_le (le_trans Common.one_le_two hp) k
  have row := coeff_row_of_gap p k m F T A hp hm hT gap
  refine (zero_scalar _ _ _ _ hq).eqSymm.eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  refine (sum_congr _ _ (.eqRefl _) test.eqSymm).eqTrans ((add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans ?_)
  exact (sum_congr _ _ row.eqSymm (.eqRefl _)).eqTrans (zero_scalar _ _ _ _ hq)

#print axioms coeff_top_of_divisible
#print axioms coeff_row_of_gap
#print axioms coeff_test_of_gap

end LeanProofs.IPRA.Algebra.FiniteSeries
