import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse

/-! # Projecting a root of unity to coprime factors of its period

The exponent selecting the D component is one modulo D and zero
modulo E. The two selected powers multiply back to the original root.
Allowing a factor of one also covers a trivial component. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CoprimePowerProjections

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (unique_coprime rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E q W m s x y : PTm n}

def exponent (D E : PTm n) := E * inverseResidue E D
ipra_subst exponent [subst_inverseResidue]

def project (W D E : PTm n) := pw W (exponent D E)
ipra_subst project [pw,subst_ap2,subst_exponent]

theorem exponent_multiple (D E : PTm n) : Γ ⊢[PRAAx] dvd E (exponent D E) :=
  dvd_of_multiple (.eqRefl (E * inverseResidue E D))

theorem exponent_residue (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] gcd D E ≐ one) :
    Γ ⊢[PRAAx] rem (exponent D E) D ≐ rem one D :=
  (rem_of_eq (mul_comm E (inverseResidue E D))).eqTrans
    (inverse_residue_mul E D (Common.pos_of_one_le hd) (Gcd.coprime_symm hc))

theorem exponent_one (hd : Γ ⊢[PRAAx] le two D) (hc : Γ ⊢[PRAAx] gcd D E ≐ one) :
    Γ ⊢[PRAAx] rem (exponent D E) D ≐ one :=
  (exponent_residue (le_trans Common.one_le_two hd) hc).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le hd) (x := one) hd).andE₂

theorem exponent_sum (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] gcd D E ≐ one) :
    Γ ⊢[PRAAx] rem (exponent D E + exponent E D) (D*E) ≐ rem one (D*E) := by
  refine unique_coprime (c := zero) (.eqRefl one) (one_mul D).eqSymm (one_mul E).eqSymm hc ?_ ?_
  · exact (rem_add_of_dvd _ (exponent_multiple E D)).eqTrans (exponent_residue hd hc)
  · exact (rem_of_eq (add_comm _ _)).eqTrans ((rem_add_of_dvd _ (exponent_multiple D E)).eqTrans
      (exponent_residue he (Gcd.coprime_symm hc)))

theorem exponent_period (D E : PTm n) : Γ ⊢[PRAAx] dvd (D*E) (exponent D E * D) := by
  unfold exponent
  exact dvd_of_multiple (k := inverseResidue E D) (by ipra_ring)

theorem exponent_detect (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] gcd D E ≐ one)
    (hit : Γ ⊢[PRAAx] dvd (D*E) (exponent D E * s)) :
    Γ ⊢[PRAAx] dvd D s := by
  have keep := (Division.rem_mul_congr_all (exponent_residue hd hc) (.eqRefl (rem s D))).eqTrans
    (rem_of_eq (one_mul s))
  exact keep.eqSymm.eqTrans (dvd_trans_all (dvd_of_multiple (.eqRefl (D*E))) hit)

/-- Equal exponents modulo any period give equal powers modulo q. -/
theorem power_congr (hq : Γ ⊢[PRAAx] le two q) (period : Γ ⊢[PRAAx] rem (pw W m) q ≐ one)
    (eq : Γ ⊢[PRAAx] rem x m ≐ rem y m) :
    Γ ⊢[PRAAx] rem (pw W x) q ≐ rem (pw W y) q := by
  have pos := Common.pos_of_two_le hq
  have small := (Division.div_mod_of_lt pos (x := one) hq).andE₂
  have skip (a k : PTm n) : Γ ⊢[PRAAx] rem (pw W (a+m*k)) q ≐ rem (pw W a) q := by
    have step := (rem_of_eq (pw_pow W m k).eqSymm).eqTrans
      ((rem_pow_congr pos (period.eqTrans small.eqSymm) k).eqTrans (rem_of_eq (pw_base_one k)))
    exact (rem_of_eq (pw_add W a (m*k))).eqTrans
      ((Division.rem_mul_congr_all (.eqRefl (rem (pw W a) q)) step).eqTrans
        (rem_of_eq (Common.mul_one_right _)))
  exact (skip x (quo y m)).eqSymm.eqTrans
    ((rem_of_eq (congrAp2 powF (Division.add_mul_eq_of_rem_eq eq) (.eqRefl W))).eqTrans
      (skip y (quo x m)))

theorem project_period (hq : Γ ⊢[PRAAx] le two q)
    (period : Γ ⊢[PRAAx] rem (pw W (D*E)) q ≐ one) :
    Γ ⊢[PRAAx] rem (pw (project W D E) D) q ≐ one := by
  have eq := (exponent_period (Γ := Γ) D E).eqTrans (rem_zero (D*E)).eqSymm
  exact (rem_of_eq (pw_pow W (exponent D E) D)).eqTrans
    ((power_congr hq period eq).eqTrans ((rem_of_eq (pw_zero W)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_two_le hq) (x := one) hq).andE₂))

theorem project_product (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] gcd D E ≐ one)
    (period : Γ ⊢[PRAAx] rem (pw W (D*E)) q ≐ one) :
    Γ ⊢[PRAAx] rem (project W D E * project W E D) q ≐ rem W q :=
  (rem_of_eq (pw_add W (exponent D E) (exponent E D)).eqSymm).eqTrans
    ((power_congr hq period (exponent_sum hd he hc)).eqTrans (rem_of_eq (pw_one W)))

/-- Exact order descends at each test exponent s. -/
theorem project_detect (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] gcd D E ≐ one)
    (detect : Γ ⊢[PRAAx] rem (pw W (exponent D E * s)) q ≐ one ⟶ dvd (D*E) (exponent D E * s)) :
    Γ ⊢[PRAAx] rem (pw (project W D E) s) q ≐ one ⟶ dvd D s :=
  .impI (exponent_detect hd.wk hc.wk (detect.wk.impE
    ((rem_of_eq (pw_pow W (exponent D E) s).eqSymm).eqTrans .hyp0)))

theorem project_nontrivial (hs : Γ ⊢[PRAAx] le one s) (lt : Γ ⊢[PRAAx] lt s D)
    (hc : Γ ⊢[PRAAx] gcd D E ≐ one)
    (detect : Γ ⊢[PRAAx] rem (pw W (exponent D E * s)) q ≐ one ⟶ dvd (D*E) (exponent D E * s)) :
    Γ ⊢[PRAAx] neg (rem (pw (project W D E) s) q ≐ one) :=
  .impI ((Common.not_dvd_of_lt hs lt).wk.impE
    ((project_detect (le_trans hs (le_of_lt lt)) hc detect).wk.impE .hyp0))

#print axioms subst_exponent
#print axioms subst_project
#print axioms exponent_multiple
#print axioms exponent_residue
#print axioms exponent_one
#print axioms exponent_sum
#print axioms exponent_period
#print axioms exponent_detect
#print axioms power_congr
#print axioms project_period
#print axioms project_product
#print axioms project_detect
#print axioms project_nontrivial

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CoprimePowerProjections
