import IPRADerivations.Algebra.FiniteSeries.RamifiedLogWeights
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.RamifiedLogInitial

/-! # The two surviving ramified logarithmic coefficients

At (1,0) and (1,1) the powers of ρ are exhausted by the denominators.
The remaining U cancels V. At (1,1) a second U acts on the adjusted
coefficient of the inverse velocity. The outside scalar absorbs the
normalizations caused by unit actions on unreduced coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open LogWeight

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem full_weight (p h F R S ρ U V s χ ω j u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (idx : Γ ⊢[PRAAx] two+(one+s)*pred p ≐ j)
    (value : Γ ⊢[PRAAx] one + val p j ≐ u)
    (exactCost : Γ ⊢[PRAAx] succ one + (s+eqb s one) ≐ two*u) :
    let q := pw p h
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] ramifiedOuter p h F R S ρ U V one s χ ω ≐
      coeffScale q F (cofactorInverse p h j * cofactorInverse p h p)
        (mul (coeffPower q F R S U u) (mul (mul V χ) ω)) := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have k : Γ ⊢[PRAAx] one+one*pred p ≐ p := by
    refine Prf.eqTrans ?_ (ValuationMul.p_pos hp.andE₁).eqSymm
    ipra_ring
  dsimp only [ramifiedOuter]
  ipra_rw [k,idx] using [subst_quadraticOuter]
  unfold quadraticOuter
  refine scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ ?_ (.eqRefl _))
  unfold quadraticWeight
  ipra_rw [ramified_val_p p hp,value,exactCost,monus_self,coeff_power_zero]
    using [subst_coeffMul,subst_coeffPower]
  exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (coeff_power_unit _ _ _ _ _ _ hq hF hR)

private theorem scaled_unit (q F c X : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F c (coeffScale q F one X) ≐ coeffScale q F c X := by
  ipra_rw [scale_mul _ _ _ _ _ pos,Common.mul_one_right] using [subst_coeffScale]

private theorem first_power (q F R S c U V χ ω : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (norm : ∀ A : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] coeffScale q F c (mul (coeffPower q F R S U one) (mul (mul V χ) ω)) ≐
      coeffScale q F c (mul χ ω) := by
  have pos := le_trans Common.one_le_two hq
  have first := (coeff_power_succ q F R S U zero).eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans (norm U))
  have pair := (coeff_mul_assoc q F R S U V χ hq hF hR).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ inv (.eqRefl _)).eqTrans (norm χ))
  ipra_rw [first,coeff_scalar_left _ _ _ _ _ _ _ pos,scaled_unit _ _ _ _ pos,
    (coeff_mul_assoc q F R S U (coeffMul q F R S V χ) ω hq hF hR).eqSymm,pair,
    coeff_scalar_left _ _ _ _ _ _ _ pos,scaled_unit _ _ _ _ pos] using [subst_coeffScale,subst_coeffMul]

private theorem second_power (q F R S c U V χ ω Ω : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (norm : ∀ A : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A)
    (hit : Γ ⊢[PRAAx] coeffMul q F R S U ω ≐ coeffScale q F one Ω) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] coeffScale q F c (mul (coeffPower q F R S U two) (mul (mul V χ) ω)) ≐
      coeffScale q F c (mul χ Ω) := by
  have pos := le_trans Common.one_le_two hq
  have pair := (coeff_power_succ q F R S U one).eqTrans (coeff_mul_comm _ _ _ _ _ _ pos hF)
  have swap := (coeff_mul_assoc q F R S U χ ω hq hF hR).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR))
  ipra_rw [pair,coeff_mul_assoc q F R S U (coeffPower q F R S U one) _ hq hF hR,
    (coeff_scalar_right q F R S c U _ pos hF).eqSymm,
    first_power _ _ _ _ _ _ _ _ _ hq hF hR inv norm,coeff_scalar_right _ _ _ _ _ _ _ pos hF,
    swap,hit,coeff_scalar_right _ _ _ _ _ _ _ pos hF,scaled_unit _ _ _ _ pos]
    using [subst_coeffScale,subst_coeffMul]

theorem ramified_outer_one_zero (p h F R S ρ U V χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (inv : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (norm : ∀ A : PTm n, let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A)
    (initial : Γ ⊢[PRAAx] ω ≐ coeffUnit (pw p h) F R S) :
    let q := pw p h
    Γ ⊢[PRAAx] ramifiedOuter p h F R S ρ U V one zero χ ω ≐
      coeffScale q F (cofactorInverse p h (p+one) * cofactorInverse p h p) χ := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have pos := le_trans Common.one_le_two hq
  have idx : Γ ⊢[PRAAx] two + (one+zero)*pred p ≐ p+one := by
    ipra_lc -natEq (ValuationMul.p_pos hp.andE₁)
  have v := (congrAdd (.eqRefl one) (ramified_val_next p hp)).eqTrans (add_zero _)
  have e : Γ ⊢[PRAAx] succ one + (zero+eqb zero one) ≐ two*one := by
    ipra_rw [eqb_of_ne (Common.ne_of_lt (le_refl one))]
    ipra_ring
  refine (full_weight _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hF hR idx v e).eqTrans ?_
  refine (first_power _ _ _ _ _ _ _ _ _ hq hF hR inv norm).eqTrans ?_
  ipra_rw [initial,coeff_mul_comm _ _ _ _ _ _ pos hF,norm χ,scaled_unit _ _ _ _ pos]
    using [subst_coeffMul,subst_coeffScale]

theorem ramified_outer_one_one (p h F R S ρ U V χ ω Ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (inv : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (norm : ∀ A : PTm n, let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A)
    (hit : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U ω ≐ coeffScale q F one Ω) :
    let q := pw p h
    Γ ⊢[PRAAx] ramifiedOuter p h F R S ρ U V one one χ ω ≐
      coeffScale q F (cofactorInverse p h (two*p) * cofactorInverse p h p) (coeffMul q F R S χ Ω) := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have idx : Γ ⊢[PRAAx] two + (one+one)*pred p ≐ two*p := by
    ipra_lc -2 * natEq (ValuationMul.p_pos hp.andE₁)
  have v : Γ ⊢[PRAAx] one + val p (two*p) ≐ two := by
    ipra_rw [ramified_val_double p hp h3]
    ipra_ring
  have e : Γ ⊢[PRAAx] succ one + (one+eqb one one) ≐ two*two := by
    ipra_rw [eqb_of_eq (Prf.eqRefl one)]
    ipra_ring
  refine (full_weight _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hF hR idx v e).eqTrans ?_
  exact second_power _ _ _ _ _ _ _ _ _ _ hq hF hR inv norm hit

#print axioms ramified_outer_one_zero
#print axioms ramified_outer_one_one

end LeanProofs.IPRA.Algebra.FiniteSeries
