import IPRADerivations.Algebra.FiniteSeries.PrimitivePowerDivisor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NumeralOrder

/-! # A single separator for a finite period

It suffices to test a power Zᵗ if every nonzero index i below
the period m has a multiple congruent to t. The order-eight instance
uses the uniform power-of-two argument with no enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (numeral_power_rem)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul shift_num subst_num)
open LeanProofs.IPRA.Foundations.LabelledInvariant (num_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem numeral_rem (a m : ℕ) (hm : 1 ≤ m) :
    Γ ⊢[PRAAx] rem (num a : PTm n) (num m) ≐ num (a % m) := by
  have row := numeral_power_rem (n := n) (Γ := Γ) a 1 m hm
  rw [pow_one] at row
  exact (congrAp2 remF (pw_one _).eqSymm (.eqRefl _)).eqTrans row

variable [Coefficients] [ModularCoefficients]

theorem separator_of_multiple (p k F R S Z m i j t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z m ≐ coeffUnit (pw p k) F R S)
    (sep : Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z t))
    (idx : Γ ⊢[PRAAx] rem (i*j) m ≐ rem t m) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z i) := by
  have hq := le_trans hp (le_base_pw hk)
  have eq := (coeff_power_mul _ _ _ _ Z i j hq hF hR).eqSymm.eqTrans
    (root_power_eq _ _ _ _ _ _ _ _ period idx)
  refine separation_error_of_power _ _ _ _ _ _ j hp hk hF hR ?_
  ipra_rw [eq] using [subst_separationError]
  exact sep

theorem primitive_residue_via_multiples (p k F R S Z : PTm n) (m t : ℕ)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (num m) ≐ coeffUnit (pw p k) F R S)
    (sep : Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z (num t)))
    (hm : 1 ≤ m) (cert : ∀ i, i < m → 0 < i → ∃ j < m, (i*j) % m = t % m) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z (num m) := by
  unfold primitiveResidue
  rw [shift_num]
  ipra_enter [hi,ne] with [hp,hk,hF,hR,period,sep] using
    [pw,subst_coeffPower,subst_coeffUnit,subst_separationError,subst_num]
  refine num_cases m hi (fun i h => ?_)
  by_cases hz : i = 0
  · subst i
    exact .botE _ (ne.wk.impE .hyp0)
  obtain ⟨j,_,hj⟩ := cert i h (Nat.pos_of_ne_zero hz)
  ipra_branch idx with [hp,hk,hF,hR,period,sep]
  ipra_rw [idx] using [subst_separationError,subst_coeffPower]
  refine separator_of_multiple _ _ _ _ _ _ _ _ (num j) _ hp hk hF hR period sep ?_
  refine (congrAp2 remF (num_mul i j) (.eqRefl _)).eqTrans ?_
  refine (numeral_rem _ _ hm).eqTrans ?_
  rw [hj]
  exact (numeral_rem _ _ hm).eqSymm

theorem primitive_residue_order_eight (p k F R S Z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (num 8) ≐ coeffUnit (pw p k) F R S)
    (sep : Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z (num 4))) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z (num 8) := by
  have four : Γ ⊢[PRAAx] dvd (num 4 : PTm n) (pw two two) :=
    dvd_of_eq (d' := num 3)
      ((pw_numeral 2 2).eqTrans (Common.mul_one_right (num 4)).eqSymm)
  have eight := num_mul (Γ := Γ) (n := n) 2 4
  ipra_rw [eight.eqSymm] using [subst_primitiveResidue]
  exact primitive_residue_half _ _ _ _ _ _ (num 4) two hp hk hF hR
    (Common.one_le_succ (num 3)) four
    ((coeff_power_congr _ _ _ _ (.eqRefl _) eight).eqTrans period) sep

#print axioms separator_of_multiple
#print axioms primitive_residue_via_multiples
#print axioms primitive_residue_order_eight

end LeanProofs.IPRA.Algebra.FiniteSeries
