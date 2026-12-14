import IPRADerivations.Algebra.FiniteSeries.RamifiedLogProjection
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum

/-! # Vanishing of the ramified outer weights after projection

Outside (1,0) and (1,1), the two denominators consume strictly
fewer powers of the root than are available. Any coefficient map
killing that root therefore kills the full summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Valuation (val)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_map_quadratic_weight_zero (f : PTm 2) (Q D R S p I r s x ρ U a u : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (kill : Γ ⊢[PRAAx] inst2 f ρ x ≐ coeffZero p I)
    (spare : Γ ⊢[PRAAx] lt (two*u) a) :
    Γ ⊢[PRAAx] inst2 f (quadraticWeight Q D R S ρ U a u) x ≐ coeffZero p I := by
  have e := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ spare)
  refine (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ?_).eqTrans (empty_product _ _ _ _ _)
  refine (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (coeff_power_congr _ _ _ _ kill e).eqTrans ?_
  exact (coeff_power_succ _ _ _ _ _ _).eqTrans (empty_product _ _ _ _ _)

theorem coeff_map_ramified_outer_zero (f : PTm 2) (p h D I R S r s x ρ U V a b χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hD : Γ ⊢[PRAAx] le one D)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (kill : Γ ⊢[PRAAx] inst2 f ρ x ≐ coeffZero p I)
    (off : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (le two a ⋎ le two b)) :
    Γ ⊢[PRAAx] inst2 f (ramifiedOuter p h D R S ρ U V a b χ ω) x ≐ coeffZero p I := by
  let k := one + a*pred p
  let j := two + (a+b)*pred p
  have hk : Γ ⊢[PRAAx] le one k := le_add_right _ _
  have hj : Γ ⊢[PRAAx] le one j := le_trans Common.one_le_two (le_add_right _ _)
  have prod := ValuationMul.val_mul hp (Common.pos_of_one_le hk) (Common.pos_of_one_le hj)
  have spare : Γ ⊢[PRAAx] lt (two * (val p k + val p j)) (succ a + (b + eqb b one)) := by
    have bound := le_congr (congrMul (.eqRefl _) prod) (.eqRefl _)
      (LogWeight.ramified_log_val p a b hp h₃ off)
    exact le_congr (.eqRefl _) (by ipra_ring) (Common.succ_le_succ bound)
  have zero := coeff_map_quadratic_weight_zero f _ _ _ _ _ _ _ _ _ _ U _ _ hom kill spare
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  refine (congrInst2 f (coeff_scalar_right _ _ _ _ _ _ _ pos hD).eqSymm (.eqRefl _)).eqTrans ?_
  refine (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ zero (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem jet_map_ramified_outer_off (f : PTm 2) (p h D I R S r s x N d ρ U V Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hD : Γ ⊢[PRAAx] le one D)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (kill : Γ ⊢[PRAAx] inst2 f ρ x ≐ coeffZero p I) :
    Γ ⊢[PRAAx] ramifiedOuterOff f p h D I R S x N d ρ U V Y χ ω := by
  unfold ramifiedOuterOff
  ipra_enter [] with [hp,h₃,hD,hom,kill] using [subst_prime,subst_coeffHom,pw,subst_inst2,
    subst_coeffZero,subst_jetMap,subst_jetZero,subst_ramifiedOuterTerm,Syn.subst_shift,Syn.shift_subst]
  ipra_enter [_ha,_hb,off] with [hp,h₃,hD,hom,kill] using [subst_prime,subst_coeffHom,pw,
    subst_inst2,subst_coeffZero,subst_jetMap,subst_jetZero,subst_ramifiedOuterTerm]
  refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
  exact coeff_map_ramified_outer_zero f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp h₃ hD hom kill off

#print axioms coeff_map_quadratic_weight_zero
#print axioms coeff_map_ramified_outer_zero
#print axioms jet_map_ramified_outer_off

end LeanProofs.IPRA.Algebra.FiniteSeries
