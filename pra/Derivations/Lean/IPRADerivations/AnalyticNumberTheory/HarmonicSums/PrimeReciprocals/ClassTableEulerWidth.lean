import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableEulerParameters
import IPRADerivations.Foundations.DyadicGain

/-! # The Euler cutoff covers the table capacity

For positive rank the sensitivity factor is positive. The squared
capacity in the error schedule then bounds the capacity itself. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.DyadicGain (le_pow_self)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (sieveCutoff)
open DeterminantErrorSchedule (exponent)
open GaussianCharacteristicSensitivity (sensitivity)
open RationalFiniteSum (dyadicCost)

private theorem sieve_width {Γ : List (Fm PTm 1)} {d r L C : PTm 1}
    (Z : PTm 1) (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le one C)
    (hl : Γ ⊢[PRAAx] le one L) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le C (sieveCutoff r d L C Z) := by
  let m := num 12 * d * L
  let K := sensitivity r (m*Z)
  let A := pw two (d*r)
  have hm : Γ ⊢[PRAAx] le one m :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 12) d (by ipra_pos) hd) hl
  have hk : Γ ⊢[PRAAx] le one K :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le Common.one_le_two r)
        (OrderTactics.factF_one_le r zero)) hr)
      (pw_one_le (le_add_left one (m*Z)) (pred r))
  have hp : Γ ⊢[PRAAx] le one (num 32*A*K) :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 32) A (by ipra_pos)
      (pw_one_le Common.one_le_two (d*r))) hk
  have sq : Γ ⊢[PRAAx] le C (C*C) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right C hc)
  have hC : Γ ⊢[PRAAx] le C (num 32*A*K*(C*C)) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hp sq)
  have hV : Γ ⊢[PRAAx] le C (exponent A K C m) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (Common.mul_le_mul hC (Common.one_le_mul _ _ hm hm))) (le_add_left _ _)
  exact le_trans (le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hm hV))
    (le_pow_self _)

theorem euler_width {M : PRAModel} {x : M.V} {E e d D L r : PTm 1}
    (ord : orderData E e d D ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (A H : PTm 1) :
    le (tableFactor e d D + d) (eulerTable E e d D A r L H).v ∈ theory M x := by
  ipra_derive [ord,size,rank]
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  exact sieve_width (dyadicCost H d + num 3 * (tableFactor e d D + d))
    hd (le_trans hd (le_add_left _ _)) size rank

#print axioms euler_width

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
