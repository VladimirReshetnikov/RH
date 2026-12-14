import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! Natural scalars in the coefficient algebra. Iterated Frobenius fixes
these scalars by Fermat's little theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (fermat_at subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_unit_one (p F R S : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffScale p F one (coeffUnit p F R S) ≐ coeffUnit p F R S := by
  have sq := unit_square p F R S hp hF hR
  exact (scalar_right_congr _ _ _ sq.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans sq)

theorem coeff_power_scaled_unit (p F R S a k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F a (coeffUnit p F R S)) k ≐
      coeffScale p F (pw a k) (coeffUnit p F R S) := by
  ipra_induct k using [subst_coeffPower,subst_coeffScale,subst_coeffUnit,pw]
  · ipra_rw [coeff_power_zero,pw_zero] using [subst_coeffScale]
    exact (coeff_unit_one _ _ _ _ hp hF hR).eqSymm
  · ipra_step [ih] with [hp,hF,hR] using [subst_coeffPower,subst_coeffScale,subst_coeffUnit,pw]
    have pos := le_trans Common.one_le_two hp
    ipra_rw [coeff_power_succ,ih,pw_succ,coeff_scalar_left _ _ _ _ _ _ _ pos,
      coeff_scalar_right _ _ _ _ _ _ _ pos hF,unit_square _ _ _ _ hp hF hR]
      using [subst_coeffMul,subst_coeffScale]
    exact scale_mul _ _ _ _ _ pos

variable [ModularCoefficients]

theorem coeff_scale_rem (p F a A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffScale p F a A ≐ coeffScale p F (rem a p) A := by
  have pos := Common.pos_of_one_le hp
  have hd : Γ ⊢[PRAAx] dvd p (p * quo a p) :=
    (div_mod_unique_at pos (add_zero _).eqSymm hp).andE₂
  refine Prf.eqTrans ?_ ((scalar_add_vec p F (p * quo a p) (rem a p) A hp).eqTrans ?_)
  · ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,.eqRefl F,(div_mod_at (x := a) pos).andE₁,.eqRefl A]
  exact (sum_congr _ _ (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp hd) (.eqRefl _)).eqTrans
    (zero_scalar _ _ _ _ hp)

theorem prime_scalar_power (p F R S a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F a (coeffUnit p F R S)) (pw p e) ≐
      coeffScale p F a (coeffUnit p F R S) := by
  have fixed : Γ ⊢[PRAAx] rem (pw a (pw p e)) p ≐ rem a p := by
    ipra_induct e using [rem,pw]
    · ipra_rw [pw_zero,pw_one] using [rem,pw]
    · ipra_step [ih] with [hp] using [rem,pw,subst_prime]
      ipra_rw [pw_succ,(pw_pow _ _ _).eqSymm] using [rem,pw]
      exact (fermat_at hp _).eqTrans ih
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (coeff_power_scaled_unit _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  refine (coeff_scale_rem _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ pos).eqSymm)
  ipra_rw [fixed] using [subst_coeffScale]

theorem prime_scalar_normalized (p F R S a m w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] rem (m*w*(a*a)) p ≐ one) :
    Γ ⊢[PRAAx] coeffScale p F (m*w)
      (coeffPower p F R S (coeffScale p F a (coeffUnit p F R S)) two) ≐ coeffUnit p F R S := by
  have pos := le_trans Common.one_le_two hp.andE₁
  ipra_rw [coeff_power_scaled_unit _ _ _ _ _ _ hp.andE₁ hF hR,Common.pw_two,
    scale_mul _ _ _ _ _ pos,coeff_scale_rem _ _ _ _ pos,he] using [subst_coeffScale]
  exact coeff_unit_one _ _ _ _ hp.andE₁ hF hR

#print axioms coeff_unit_one
#print axioms coeff_power_scaled_unit
#print axioms coeff_scale_rem
#print axioms prime_scalar_power
#print axioms prime_scalar_normalized

end LeanProofs.IPRA.Algebra.FiniteSeries
