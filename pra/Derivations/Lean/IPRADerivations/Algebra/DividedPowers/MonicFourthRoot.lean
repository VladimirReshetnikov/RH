import IPRADerivations.Algebra.DividedPowers.PrimePowerFourthRoot
import IPRADerivations.Algebra.DividedPowers.MonicRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery
import IPRADerivations.Algebra.FiniteSeries.FourthPowerParameter

/-! # An exact fourth root in a split monic extension

Over a weighted degree-D presentation, the degree-4D generator Z
satisfies (Z⁴ + δ)ᴰ = pu. Correct it at precision pᵏ to obtain a
fourth root of −δ. Only p odd and δ prime to p are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open MonicCoefficients Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def monicFourthRoot (p k D s t u δ : PTm n) :=
  let q := pw p k
  let F := two*(two*D)
  let T := fourthRelation q p D s u δ
  primePowerFourthRoot q F T t p k D δ (basis q F one) (fourthParameter q p D s t u δ)
omit [Coefficients] in
ipra_subst monicFourthRoot [pw,subst_fourthRelation,subst_primePowerFourthRoot,subst_basis,
  subst_fourthParameter]

variable [ModularCoefficients]

theorem constant_translated_fourth (c : TableContext Γ) (Z δ : PTm n) :
    constantTable c Z ^ 4 = constantTable c
      (translatedSquare c.q c.F c.R c.S (translatedSquare c.q c.F c.R c.S Z zero) δ) -
      tableScalar c δ := by
  have hz : tableScalar c zero = 0 := (table_scalar_num c 0).trans Nat.cast_zero
  rw [show 4 = 2*2 by decide, pow_mul, constant_translated_square c Z zero, hz, sub_zero]
  exact constant_translated_square c _ δ

theorem monic_fourth_root [MonicCoefficients] [CoordinateCoefficients] (p k D s t u δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (unit : Γ ⊢[PRAAx] neg (dvd p δ)) :
    let q := pw p k
    let F := two*(two*D)
    let T := fourthRelation q p D s u δ
    let α := monicFourthRoot p k D s t u δ
    Γ ⊢[PRAAx] coeffPower q F T t α (two*two) ≐
      coeffScale q F (pred q) (coeffScalar q F T t δ) := by
  intro q F T α
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  let c : TableContext Γ := ⟨q,F,T,t,one,hq,hF,ht⟩
  exact prime_power_fourth_root c p k D δ (basis q F one) (fourthParameter q p D s t u δ)
    (coeffScale q F u (coeffUnit q F T t)) rfl hk (le_refl one) hp odd unit
    (constant_translated_fourth c _ δ) (fourth_parameter_power q p D s t u δ hq hD)

theorem monic_fourth_root_of_unit [MonicCoefficients] [CoordinateCoefficients]
    (p k D s t u m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (unit : Γ ⊢[PRAAx] neg (dvd p m)) :
    let q := pw p k
    let δ := pred q * m
    let F := two*(two*D)
    let T := fourthRelation q p D s u δ
    let α := monicFourthRoot p k D s t u δ
    Γ ⊢[PRAAx] coeffPower q F T t α (two*two) ≐ coeffScalar q F T t m := by
  intro q δ F T α
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ pos
  have nd := AnalyticNumberTheory.ModularArithmetic.prime_not_dvd_mul hp
    (AnalyticNumberTheory.ModularArithmetic.prime_not_dvd_pred_power p k hp hk) unit
  have eq := monic_fourth_root p k D s t u δ hp hk hD odd nd
  let c : TableContext Γ := ⟨q,F,T,t,one,hq,hF,ht⟩
  refine of_table_const_exact c (le_refl one) (coeff_power_unit _ _ _ _ _ _ hq hF ht)
    (scalar_unit_fixed _ _ _ _ _ hq hF ht) ?_
  refine (constant_table_congr c eq).trans ((of_table_const_neg c _).trans ?_)
  have neg : tableScalar c δ = -tableScalar c m :=
    (constant_table_congr c (scale_mul q F (pred q) m (coeffUnit q F T t) pos).eqSymm).trans
      (of_table_const_neg c _)
  exact (congrArg Neg.neg neg).trans (neg_neg _)

#print axioms monic_fourth_root_of_unit
#print axioms subst_monicFourthRoot
#print axioms constant_translated_fourth
#print axioms monic_fourth_root

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
