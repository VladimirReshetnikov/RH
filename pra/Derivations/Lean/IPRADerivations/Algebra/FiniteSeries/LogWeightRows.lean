import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.RamifiedLogInitial
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # Coefficient rows for successive integrations

The input χ already includes the sign of the first differential.
The second input ω has the extra factor p at s = 1 removed.
The same first integral occurs for every s. Only the initial pair
r = s = 0 requires a separate inverse, that of p+1. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open Primes (prime)
open LogWeight
open ModularArithmetic (primePowerInverse subst_primePowerInverse prime_power_inverse)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logInner (p h F R S U r χ : PTm n) :=
  let q := pw p h
  coeffScale q F (innerWeight p h r)
    (coeffMul q F R S (coeffPower q F R S U r) χ)
omit [Coefficients] in
ipra_subst logInner [pw,subst_innerWeight]

def logDifferential (p h F R S U s ω : PTm n) :=
  let q := pw p h
  coeffScale q F (pw p (s + eqb s one))
    (coeffMul q F R S (coeffPower q F R S U s) ω)
omit [Coefficients] in
ipra_subst logDifferential [pw,subst_eqb]

def logOuterTail (p h F R S U r s χ ω : PTm n) :=
  let q := pw p h
  let mul := coeffMul q F R S
  let u := coeffPower q F R S U
  coeffScale q F (outerWeight p h r s) (mul (mul (u r) χ) (mul (u s) ω))
omit [Coefficients] in
ipra_subst logOuterTail [pw,subst_outerWeight]

def logOuter (p h F R S U r s χ ω : PTm n) :=
  let q := pw p h
  let mul := coeffMul q F R S
  let u := coeffUnit q F R S
  select (eqb (r+s) zero)
    (coeffScale q F p (logOuterTail p h F R S U r s χ ω))
    (coeffScale q F (primePowerInverse p h (succ p)) (mul (mul u χ) (mul u ω)))
omit [Coefficients] in
ipra_subst logOuter [pw,subst_logOuterTail,subst_select,subst_eqb,subst_primePowerInverse]

theorem log_outer_zero (p h F R S U χ ω : PTm n) :
    let q := pw p h
    let mul := coeffMul q F R S
    let u := coeffUnit q F R S
    Γ ⊢[PRAAx] logOuter p h F R S U zero zero χ ω ≐
      coeffScale q F (primePowerInverse p h (succ p)) (mul (mul u χ) (mul u ω)) :=
  select_one _ _ _ (eqb_of_eq (add_zero _))

theorem log_outer_high (p h F R S U r s χ ω : PTm n) (hl : Γ ⊢[PRAAx] le one (r+s)) :
    Γ ⊢[PRAAx] logOuter p h F R S U r s χ ω ≐
      coeffScale (pw p h) F p (logOuterTail p h F R S U r s χ ω) :=
  select_zero _ _ _ (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hl)))

theorem log_inner_zero (p h F R S U χ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) :
    let q := pw p h
    Γ ⊢[PRAAx] logInner p h F R S U zero χ ≐ coeffMul q F R S (coeffUnit q F R S) χ := by
  dsimp only [logInner]
  ipra_rw [inner_weight_zero _ _ hp hh,coeff_power_zero] using [subst_coeffScale,subst_coeffMul]
  exact one_product _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

theorem log_differential_zero (p h F R S U ω : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p h
    Γ ⊢[PRAAx] logDifferential p h F R S U zero ω ≐ coeffMul q F R S (coeffUnit q F R S) ω := by
  dsimp only [logDifferential]
  ipra_rw [eqb_of_ne (Common.ne_of_lt (le_refl (Γ := Γ) one)),add_zero,pw_zero,coeff_power_zero]
    using [subst_coeffScale,subst_coeffMul,pw]
  exact one_product _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

theorem log_differential_row (p h F R S U s ω W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] W ≐ coeffScale (pw p h) F (pw p (eqb s one)) ω) :
    let q := pw p h
    Γ ⊢[PRAAx] logDifferential p h F R S U s ω ≐
      coeffScale q F (pw p s) (coeffMul q F R S (coeffPower q F R S U s) W) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  dsimp only [logDifferential]
  ipra_rw [hs,coeff_scalar_right _ _ _ _ _ _ _ pos hF,scale_mul _ _ _ _ _ pos,pw_add]
    using [subst_coeffScale,subst_coeffMul,pw]

variable [ModularCoefficients]

theorem coeff_scale_residue (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  refine (coeff_scale_rem _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hq).eqSymm)
  ipra_rw [eq] using [subst_coeffScale]

theorem log_inner_row (p h F R S U r χ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hh : Γ ⊢[PRAAx] le one h) :
    let q := pw p h
    let k := p + r * pred (pw p two)
    Γ ⊢[PRAAx] coeffScale q F k (logInner p h F R S U r χ) ≐
      coeffScale q F (pw p (succ r)) (coeffMul q F R S (coeffPower q F R S U r) χ) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  exact (scale_mul _ _ _ _ _ pos).eqTrans
    (coeff_scale_residue _ _ _ _ _ pos (inner_weight p h r hp h3 hh))

private theorem outer_row_zero (p h F R S U χ ω : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) :
    let q := pw p h
    Γ ⊢[PRAAx] coeffScale q F (succ p) (logOuter p h F R S U zero zero χ ω) ≐
      coeffMul q F R S (logInner p h F R S U zero χ) (logDifferential p h F R S U zero ω) := by
  have h2 := hp.andE₁
  have hd := ValuationMul.p_pos h2
  have unit : Γ ⊢[PRAAx] neg (dvd p (succ p)) :=
    .impI ((ValuationMul.not_dvd_one h2.wk).impE
      (DiophantineNumberTheory.Coprime.dvd_sub' hd.wk (dvd_congr (by ipra_ring) Prf.hyp0)
        (DiophantineNumberTheory.Coprime.dvd_self' hd.wk)))
  have pos := pw_one_le (le_trans Common.one_le_two h2) h
  have inv := prime_power_inverse p h (succ p) hp hh unit
  dsimp only
  ipra_rw [log_outer_zero,log_inner_zero _ _ _ _ _ _ _ hp hh,log_differential_zero _ _ _ _ _ _ _ hp,
    scale_mul _ _ _ _ _ pos,coeff_scale_rem _ _ _ _ pos,mul_comm (succ p) _,inv]
    using [subst_coeffScale,subst_coeffMul,rem]
  exact one_product _ _ _ _ _ _ pos

theorem log_outer_row (p h F R S U r s χ ω : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p h
    let j := succ p + (r+s)*pred (pw p two)
    Γ ⊢[PRAAx] coeffScale q F j (logOuter p h F R S U r s χ ω) ≐
      coeffMul q F R S (logInner p h F R S U r χ) (logDifferential p h F R S U s ω) := by
  dsimp only
  ipra_cases (zero_or_succ (r+s)) as [low,hi] with [hp,h3,hh,hF]
  · have hr := le_antisymm (le_congr (.eqRefl _) low (le_add_right _ _)) (zero_le _)
    have hs := le_antisymm (le_congr (.eqRefl _) low (le_add_left _ _)) (zero_le _)
    ipra_rw [low,zero_mul,add_zero,hr,hs] using [subst_coeffScale,subst_coeffMul,subst_logInner,
      subst_logDifferential,subst_logOuter]
    exact outer_row_zero _ _ _ _ _ _ _ _ hp hh
  · have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
    have hl := Common.one_le_of_pos hi
    refine (scalar_right_congr _ _ _ (log_outer_high _ _ _ _ _ _ _ _ _ _ hl)).eqTrans ?_
    dsimp only [logOuterTail,logInner,logDifferential]
    ipra_rw [scale_mul _ _ p _ _ pos,scale_mul _ _ _ _ _ pos,
      coeff_scalar_left _ _ _ _ _ _ _ pos,coeff_scalar_right _ _ _ _ _ _ _ pos hF,
      scale_mul _ _ _ _ _ pos] using [subst_coeffScale,subst_coeffMul]
    exact coeff_scale_residue _ _ _ _ _ pos (outer_weight p h r s hp h3 hh hl)

#print axioms log_outer_row
#print axioms log_outer_zero
#print axioms log_outer_high
#print axioms log_inner_zero
#print axioms log_differential_zero
#print axioms log_differential_row
#print axioms coeff_scale_residue
#print axioms log_inner_row

end LeanProofs.IPRA.Algebra.FiniteSeries
