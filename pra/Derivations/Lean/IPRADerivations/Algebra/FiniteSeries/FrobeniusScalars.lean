import IPRADerivations.Algebra.FiniteSeries.CharFrobenius
import IPRADerivations.Algebra.FiniteSeries.ScalarJetPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Frobenius fixes the scalars of a packet of prime modulus

In a monic packet of prime modulus `p`, a scalar multiple `c · e₀` of the unit
`e₀ = basis 0` depends only on `c` modulo `p` (`scale_rem`), its powers are
`c^k · e₀` (`scaled_basis_power`), and by Fermat it is fixed by the power `p`
(`scalar_fermat`) and by every power `p^m` (`scalar_fermat_pow`). With
`CharFrobenius.frobenius_add` this makes the `p^m`-power commute with the
evaluation of a polynomial with scalar coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A scalar acts through its residue. -/
theorem scale_rem (p F a V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffScale p F a V ≐ coeffScale p F (rem a p) V := by
  have s := Common.pos_of_one_le hp
  have d := (div_mod_at (x := a) s).andE₁
  have dv : Γ ⊢[PRAAx] dvd p (p * quo a p) :=
    dvd_congr_left s.eqSymm (dvd_of_eq (w := quo a p) (congrMul s (.eqRefl _)))
  refine (scale_scalar_congr p F V d).eqTrans ((scalar_add_vec p F _ _ V hp).eqTrans ?_)
  exact (sum_congr _ _ (ModularCoefficients.coeff_scale_dvd p F _ V hp dv) (.eqRefl _)).eqTrans
    (zero_scalar p F _ V hp)

theorem power_base_congr' (q F R S k : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coeffPower q F R S A k ≐ coeffPower q F R S B k := by
  ipra_rw [h] using [subst_coeffPower]

variable [MonicCoefficients]

/-- Powers of a scaled unit. -/
theorem scaled_basis_power (q F R S c k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F c (basis q F zero)) k ≐
      coeffScale q F (pw c k) (basis q F zero) := by
  have base : Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F c (basis q F zero)) zero ≐
      coeffScale q F (pw c zero) (basis q F zero) :=
    (coeff_power_zero _ _ _ _ _).eqTrans ((MonicCoefficients.unit_basis q F R S hq hF hR).eqTrans
      ((scale_one_basis q F R S hq hF hR).eqSymm.eqTrans (scale_scalar_congr q F _ (pw_zero c).eqSymm)))
  ipra_induct k using [subst_coeffPower,subst_coeffScale,subst_basis,pw]
  · exact base
  · ipra_step [ih] with [base,hq,hF,hR] using [subst_coeffPower,subst_coeffScale,subst_basis,pw]
    exact (coeff_power_succ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans
      ((mul_scaled_basis _ _ _ _ _ _ hq hF hR).eqTrans (scale_scalar_congr _ _ _ (pw_succ _ _).eqSymm)))

/-- Fermat in the packet: a scaled unit is fixed by the power `p`. -/
theorem scalar_fermat (p F R S c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F c (basis p F zero)) p ≐ coeffScale p F c (basis p F zero) := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  exact (scaled_basis_power p F R S c p h2 hF hR).eqTrans ((scale_rem p F _ _ pos).eqTrans
    ((scale_scalar_congr p F _ (LeanProofs.IPRA.AnalyticNumberTheory.Fermat.fermat_at hp c)).eqTrans (scale_rem p F c _ pos).eqSymm))

/-- A scaled unit is fixed by every power `p^m`. -/
theorem scalar_fermat_pow (p F R S c m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F c (basis p F zero)) (pw p m) ≐ coeffScale p F c (basis p F zero) := by
  have h2 := hp.andE₁
  have base : Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F c (basis p F zero)) (pw p zero) ≐
      coeffScale p F c (basis p F zero) := by
    have one_c : Γ ⊢[PRAAx] pw c (pw p zero) ≐ c :=
      (congrAp2 powF (pw_zero p) (.eqRefl c)).eqTrans ((pw_succ c zero).eqTrans
        ((congrMul (pw_zero c) (.eqRefl c)).eqTrans (one_mul c)))
    exact (scaled_basis_power p F R S c _ h2 hF hR).eqTrans (scale_scalar_congr p F _ one_c)
  have fer := scalar_fermat p F R S c hp hF hR
  ipra_induct m using [subst_coeffPower,subst_coeffScale,subst_basis,pw]
  · exact base
  · ipra_step [ih] with [base,fer,h2,hF,hR] using [subst_coeffPower,subst_coeffScale,subst_basis,pw]
    refine (power_exponent_congr _ _ _ _ _ (pw_succ _ _)).eqTrans ((coeff_power_mul _ _ _ _ _ _ _ h2 hF hR).eqTrans ?_)
    exact (power_base_congr' _ _ _ _ _ ih).eqTrans fer

#print axioms scale_rem
#print axioms scalar_fermat_pow

end LeanProofs.IPRA.Algebra.FiniteSeries
