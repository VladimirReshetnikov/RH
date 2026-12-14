import IPRADerivations.Algebra.FiniteSeries.LogWeightRows

/-! # Leading coefficient of the outer logarithmic integral

Multiplication by p+1 clears the denominator of the initial row.
Modulo p this factor acts as one, and the negative sign modulo
a multiple of p becomes the negative sign modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open private outer_row_zero from IPRADerivations.Algebra.FiniteSeries.LogWeightRows

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_outer_leading (p h F R S U χ ω A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (fixed : Γ ⊢[PRAAx] coeffMul (pw p h) F R S (coeffUnit (pw p h) F R S) A ≐ A)
    (hχ : Γ ⊢[PRAAx] χ ≐ coeffScale (pw p h) F (pred (pw p h)) A)
    (hω : Γ ⊢[PRAAx] ω ≐ coeffUnit (pw p h) F R S) :
    let q := pw p h
    Γ ⊢[PRAAx] coeffScale q F (succ p) (logOuter p h F R S U zero zero χ ω) ≐
      coeffScale q F (pred q) A := by
  let q := pw p h
  let u := coeffUnit q F R S
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have pos := le_trans Common.one_le_two hq
  have norm : Γ ⊢[PRAAx] coeffMul q F R S u χ ≐ χ :=
    (mul_pair_congr _ _ _ _ (.eqRefl _) hχ).eqTrans
      ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
        ((scalar_right_congr _ _ _ fixed).eqTrans hχ.eqSymm))
  refine (outer_row_zero _ _ _ _ _ _ _ _ hp hh).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (b' := u) ((log_inner_zero _ _ _ _ _ _ _ hp hh).eqTrans norm)
    ((log_differential_zero _ _ _ _ _ _ _ hp).eqTrans ?_)).eqTrans ?_
  · exact (mul_pair_congr _ _ _ _ (.eqRefl _) hω).eqTrans (unit_square _ _ _ _ hq hF hR)
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (norm.eqTrans hχ)

omit [Coefficients] [ModularCoefficients] in
theorem rem_pred_multiple (p q : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le one q) (hdiv : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] rem (pred q) p ≐ rem (pred p) p := by
  have pos := Common.pos_of_one_le hp
  have e : Γ ⊢[PRAAx] pred q + p * one ≐ pred p + p * quo q p := by
    refine (congrAdd (.eqRefl _) ((Common.mul_one_right _).eqTrans pos)).eqTrans ?_
    refine Prf.eqTrans ?_ (congrAdd (.eqRefl _)
      ((eq_of_dvd' pos hdiv).eqSymm.eqTrans (Common.pos_of_one_le hq))).eqSymm
    ipra_ring
  exact (Division.div_mod_add_mul (k := one) pos).andE₂.eqSymm.eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (Division.div_mod_add_mul pos).andE₂)

theorem coeff_projected_sign (p q I A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hdiv : Γ ⊢[PRAAx] dvd p q)
    (eq : Γ ⊢[PRAAx] coeffScale p I (succ p) (coeffScale p I one A) ≐
      coeffScale p I (pred q) (coeffScale p I one B)) :
    Γ ⊢[PRAAx] coeffScale p I one A ≐ coeffScale p I (pred p) B := by
  have head : Γ ⊢[PRAAx] rem (succ p) p ≐ rem one p :=
    (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
      (Division.div_mod_add_mul (k := one) (Common.pos_of_one_le hp)).andE₂
  ipra_rw [scale_mul _ _ _ _ _ hp,scale_mul _ _ _ _ _ hp,Common.mul_one_right,
    Common.mul_one_right] at eq using [subst_coeffScale]
  exact (coeff_scale_residue _ _ _ _ _ hp head).eqSymm.eqTrans
    (eq.eqTrans (coeff_scale_residue _ _ _ _ _ hp (rem_pred_multiple _ _ hp hq hdiv)))

#print axioms log_outer_leading
#print axioms rem_pred_multiple
#print axioms coeff_projected_sign

end LeanProofs.IPRA.Algebra.FiniteSeries
