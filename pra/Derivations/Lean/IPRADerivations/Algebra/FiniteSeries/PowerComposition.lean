import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Powers of powers and pairs of prime-power exponents -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_power_congr (q F R S N : PTm n) {A B i j : PTm n}
    (e : Γ ⊢[PRAAx] A ≐ B) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] jetPower q F R S N A i ≐ jetPower q F R S N B j := by
  ipra_rw [e,h] using [subst_jetPower]

theorem jet_power_power (q F R S N A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetPower q F R S N A i) j ≐
      jetPower q F R S N A (i*j) := by
  ipra_induct j using [subst_jetPower]
  · ipra_rw [jet_power_zero,mul_zero,jet_power_zero] using [subst_jetPower]
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower]
    ipra_rw [jet_power_succ,ih,mul_succ] using [subst_jetPower,subst_jetMul]
    exact (jet_power_add _ _ _ _ _ _ _ _ hq hF hR).eqSymm

/-- Group a pair of exponents by their smaller index and their gap.
This equality holds before reduction to characteristic p. -/
theorem jet_power_gap (q F R S N A p e j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let P := jetPower q F R S N
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (P A (pw p j)) (P A (pw p (j+e))) ≐
      P (mul (P A (pw p e)) A) (pw p j) := by
  intro P mul
  refine (jet_power_add _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (jet_power_congr q F R S N
    (jet_power_succ q F R S N A (pw p e)) (.eqRefl (pw p j)))
  refine Prf.eqTrans ?_ (jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine jet_power_congr _ _ _ _ _ (.eqRefl _) ?_
  ipra_rw [pw_add]
  ipra_ring

#print axioms jet_power_congr
#print axioms jet_power_power
#print axioms jet_power_gap

end LeanProofs.IPRA.Algebra.FiniteSeries
