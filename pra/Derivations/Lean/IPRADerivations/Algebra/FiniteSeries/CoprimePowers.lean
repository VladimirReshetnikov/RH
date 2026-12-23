import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.OrderTactics

/-! # Coprime exponents preserve separation

In a coefficient algebra with zero divisors, the separator of a nontrivial
power also supplies the inverse needed to sum a proper subgroup. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p F R S A D u w m : PTm n}

theorem separated_powers_of_coprime
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hD : Γ ⊢[PRAAx] le one D) (sep : Γ ⊢[PRAAx] separatedPowers p F R S A D)
    (cop : Γ ⊢[PRAAx] gcd u D ≐ one) :
    Γ ⊢[PRAAx] separatedPowers p F R S (coeffPower p F R S A u) D := by
  unfold separatedPowers
  refine .andI (root_power_period _ _ _ _ _ _ _ hp hF hR sep.andE₁) ?_
  ipra_enter [hi,ne] with [hp,hF,hR,hD,sep,cop] using
    [pw,subst_coeffPower,subst_separatedPowers,↓Gcd.subst_gcd]
  ipra_scope i sh Δ shifting [p,F,R,S,A,D,u]
  have off := Common.not_dvd_of_lt (OrderTactics.one_le_of_ne_zero ne) hi
  have miss : Δ ⊢[PRAAx] neg (dvd D' (u' * i)) :=
    .impI (.impE off.wk (Gcd.gauss (Gcd.coprime_symm cop.wk) Prf.hyp0))
  ipra_rw [(coeff_power_mul p' F' R' S' A' u' i hp hF hR).eqSymm] using [subst_separatedFromOne]
  exact (separated_power _ _ _ _ _ _ _ hp hF hR hD sep miss).andE₂

theorem separated_power_of_lt (sep : Γ ⊢[PRAAx] separatedPowers p F R S A D)
    (hw : Γ ⊢[PRAAx] le one w) (small : Γ ⊢[PRAAx] lt w D) :
    Γ ⊢[PRAAx] separatedFromOne p F R S (coeffPower p F R S A w) := by
  unfold separatedPowers at sep
  have powers := sep.andE₂
  have nz := OrderTactics.ne_zero_of_one_le hw
  ipra_elim powers at w with [small,nz] using [subst_separatedFromOne,subst_coeffPower,neg]

theorem separated_root_of_factor
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (sep : Γ ⊢[PRAAx] separatedPowers p F R S A D) (fact : Γ ⊢[PRAAx] D ≐ m*w)
    (hm : Γ ⊢[PRAAx] le two m) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] separatedRoot p F R S (coeffPower p F R S A w) m := by
  have step := Order.mul_lt_mul_right hw (show Γ ⊢[PRAAx] lt one m from hm)
  have small := lt_congr (one_mul w) fact.eqSymm step
  refine .andI ?_ (separated_power_of_lt sep hw small)
  refine (coeff_power_mul p F R S A w m hp hF hR).eqSymm.eqTrans ?_
  exact (coeff_power_congr p F R S (.eqRefl A) ((mul_comm w m).eqTrans fact.eqSymm)).eqTrans sep.andE₁

#print axioms separated_powers_of_coprime
#print axioms separated_power_of_lt
#print axioms separated_root_of_factor

end LeanProofs.IPRA.Algebra.FiniteSeries
