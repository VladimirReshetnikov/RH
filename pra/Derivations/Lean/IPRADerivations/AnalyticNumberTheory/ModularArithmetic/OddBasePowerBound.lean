import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicGenerator
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # A lower bound on even exponents returning an odd base to one

Apply the exact order formula to the square of the odd base. One of the
two consecutive factors in `(ℓ²−1)/4` is odd. Only the other contributes
to its power of two, and that factor is at most `(ℓ+1)/2`. -/

set_option autoImplicit false
set_option maxHeartbeats 975000

namespace LeanProofs.IPRA.AnalyticNumberTheory.OddBasePowerBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open DyadicGenerator (level generator level_power generator_coprime order_at_level rem_two_of_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem generator_bound (ℓ i s k u : PTm n)
    (iPos : Γ ⊢[PRAAx] le one i)
    (square : Γ ⊢[PRAAx] pw ℓ two ≐ generator k u)
    (odd : Γ ⊢[PRAAx] rem u two ≐ one)
    (factorSize : Γ ⊢[PRAAx] le (pw two (succ k)) (ℓ+one))
    (residue : Γ ⊢[PRAAx] rem (pw ℓ (two*i)) (pw two (succ s)) ≐ rem one (pw two (succ s))) :
    Γ ⊢[PRAAx] le (pw two s) ((ℓ+one)*i) := by
  let j := monus s (succ k)
  let g := generator k u
  let M := level k j
  ipra_rcases lt_or_le (succ k) s as less | hge with [iPos, square, odd, factorSize, residue]
  · let Δ := lt (succ k) s :: Γ
    have split : Δ ⊢[PRAAx] s ≐ succ k+j := eq_add_of_le (le_of_lt less)
    have move : Δ ⊢[PRAAx] pw two (succ s) ≐ M := by
      dsimp only [M]
      ipra_rw [split, succ_add k j, level_power k j]
    have power : Δ ⊢[PRAAx] pw g i ≐ pw ℓ (two*i) := by
      dsimp only [g]
      ipra_rw [← square, pw_pow ℓ two i]
    have h : Δ ⊢[PRAAx] rem (pw g i) M ≐ rem one M := by
      ipra_rw [power, ← move]
      exact residue
    have mPos : Δ ⊢[PRAAx] M ≐ succ (pred M) := by
      apply Common.pos_of_one_le
      ipra_rw [← move]
      exact pw_one_le Common.one_le_two (succ s)
    have size := PrimePowerOrder.exponent_lower mPos (generator_coprime k u j)
      (order_at_level k u j odd) iPos h
    ipra_rw [split, pw_add two (succ k) j]
    exact Common.mul_le_mul factorSize size
  · ipra_le! with [le_trans (pw_le_pw_exp Common.one_le_two hge) factorSize,
      Common.mul_le_mul (le_refl (ℓ+one)) iPos]

private theorem bound_from_half (ℓ i s a b c : PTm n)
    (half : Γ ⊢[PRAAx] ℓ ≐ two*a+one)
    (factor : Γ ⊢[PRAAx] a*(a+one) ≐ b*c)
    (bPos : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (bSmall : Γ ⊢[PRAAx] le b (a+one)) (cOdd : Γ ⊢[PRAAx] rem c two ≐ one)
    (iPos : Γ ⊢[PRAAx] le one i)
    (residue : Γ ⊢[PRAAx] rem (pw ℓ (two*i)) (pw two (succ s)) ≐ rem one (pw two (succ s))) :
    Γ ⊢[PRAAx] le (pw two s) ((ℓ+one)*i) := by
  let k := val two b
  let v := quo b (pw two k)
  let u := v*c
  have twoLe : Γ ⊢[PRAAx] le two (two : PTm n) := le_refl two
  have parts : Γ ⊢[PRAAx] b ≐ pw two k*v := cof_eq twoLe
  have vOdd := rem_two_of_not_dvd v (cof_not_dvd twoLe bPos)
  have oneSmall := (Division.div_mod_of_lt (Γ := Γ) Common.two_pos (le_refl two)).andE₂.eqSymm
  have odd : Γ ⊢[PRAAx] rem u two ≐ one :=
    (rem_mul_congr_both Common.two_pos (vOdd.eqTrans oneSmall) (cOdd.eqTrans oneSmall)).eqTrans
      ((congrAp2 remF (one_mul one) (.eqRefl two)).eqTrans oneSmall.eqSymm)
  have square : Γ ⊢[PRAAx] pw ℓ two ≐ generator k u := by
    have h4 : Γ ⊢[PRAAx] (two*a+one)*(two*a+one) ≐ num 4*(a*(a+one))+one := by ipra_ring
    unfold generator level u
    ipra_rw [Common.pw_two ℓ, half, h4, factor, parts, add_zero k]
    ipra_ring
  have lower := dvd_le_of_pos (dvd_of_multiple parts) bPos
  have scaleSize : Γ ⊢[PRAAx] le (pw two (succ k)) (ℓ+one) := by
    ipra_rw [pw_succ two k, half]
    ipra_le! with [le_trans lower bSmall]
  exact generator_bound ℓ i s k u iPos square odd scaleSize residue

/-- If `ℓ > 1` is odd, `i > 0` and `ℓ^(2i) ≡ 1 (mod 2^(s+1))`,
then `2^s ≤ (ℓ+1)i`. -/
theorem short_even_power_bound (ℓ i s : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ) (odd : Γ ⊢[PRAAx] neg (dvd two ℓ))
    (iPos : Γ ⊢[PRAAx] le one i)
    (residue : Γ ⊢[PRAAx] rem (pw ℓ (two*i)) (pw two (succ s)) ≐ rem one (pw two (succ s))) :
    Γ ⊢[PRAAx] le (pw two s) ((ℓ+one)*i) := by
  let a := quo ℓ two
  have rOne := rem_two_of_not_dvd ℓ odd
  have half : Γ ⊢[PRAAx] ℓ ≐ two*a+one :=
    (div_mod ℓ one).andE₁.eqTrans (congrAdd (.eqRefl _) rOne)
  have positive : Γ ⊢[PRAAx] a ≐ succ (pred a) := by
    ipra_rcases zero_or_succ a as ha0 | has with [half, ℓLarge]
    · ipra_rw [ha0] at half
      exact not_succ_le_self one _ (le_congr (.eqRefl _) (half.eqTrans (by ipra_ring)) ℓLarge)
    · exact has
  have small := (div_mod (Γ := Γ) a one).andE₂
  ipra_rcases zero_or_succ (rem a two) as h0 | hs with [half, positive, small, iPos, residue]
  · have cOdd : (rem a two ≐ zero) :: Γ ⊢[PRAAx] rem (a+one) two ≐ one := by
      exact (rem_of_eq (add_comm a one)).eqTrans ((rem_add_of_dvd one h0).eqTrans
        (Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂)
    exact bound_from_half ℓ i s a a (a+one) half (.eqRefl _) positive (le_add_right _ _) cOdd iPos residue
  · have cOdd := le_antisymm (Order.le_of_lt_succ small) (Common.one_le_of_pos hs)
    exact bound_from_half ℓ i s a (a+one) a half (mul_comm _ _)
      (Common.pos_of_one_le (le_add_left one a)) (le_refl _) cOdd iPos residue

end LeanProofs.IPRA.AnalyticNumberTheory.OddBasePowerBound

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddPrimePowerBound
export LeanProofs.IPRA.AnalyticNumberTheory.OddBasePowerBound
  (short_even_power_bound)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddPrimePowerBound
