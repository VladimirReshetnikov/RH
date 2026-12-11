import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendDyadicGenerator
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! A short even power of an odd base cannot have trivial residue
at a large dyadic modulus. Apply the exact dyadic order to its square. -/

set_option autoImplicit false
set_option maxHeartbeats 975000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddPrimePowerBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_eq_succ_pred cof_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (pw_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open BehrendDyadicGenerator (level generator level_power generator_coprime order_at_level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem two_pos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) :=
  Common.succ_pos one

private theorem pow_pos (t : PTm n) :
    Γ ⊢[PRAAx] pw two t ≐ succ (pred (pw two t)) :=
  Common.pos_of_one_le (pw_one_le Common.one_le_two t)

private theorem rem_two_of_not_dvd (x : PTm n) (h : Γ ⊢[PRAAx] neg (dvd two x)) :
    Γ ⊢[PRAAx] rem x two ≐ one := by
  have sm := (div_mod (Γ := Γ) x one).andE₂
  refine .orE (zero_or_succ (rem x two)) (.botE _ (.impE h.wk Prf.hyp0)) ?_
  exact le_antisymm (Order.le_of_lt_succ sm.wk) (Common.one_le_of_pos Prf.hyp0)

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
      ipra_rw [← square, pw_mul ℓ two i]
    have h : Δ ⊢[PRAAx] rem (pw g i) M ≐ rem one M := by
      ipra_rw [power, ← move]
      exact residue
    have mPos : Δ ⊢[PRAAx] M ≐ succ (pred M) := by
      apply Common.pos_of_one_le
      ipra_rw [← move]
      exact pw_one_le Common.one_le_two (succ s)
    have divides := order_dvd_of_pow (generator_coprime k u j) mPos h
    have size := dvd_le' (pow_pos j) (dvd_congr_left (order_at_level k u j odd) divides)
      (Common.pos_of_one_le iPos)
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
  have vPos : Γ ⊢[PRAAx] v ≐ succ (pred v) := cof_eq_succ_pred twoLe bPos
  have vOdd := rem_two_of_not_dvd v (cof_not_dvd twoLe bPos)
  have oneSmall := (rem_small (Γ := Γ) two_pos (le_refl two)).eqSymm
  have odd : Γ ⊢[PRAAx] rem u two ≐ one :=
    (rem_mul_congr_both two_pos (vOdd.eqTrans oneSmall) (cOdd.eqTrans oneSmall)).eqTrans
      ((congrAp2 remF (one_mul one) (.eqRefl two)).eqTrans oneSmall.eqSymm)
  have square : Γ ⊢[PRAAx] pw ℓ two ≐ generator k u := by
    have h4 : Γ ⊢[PRAAx] (two*a+one)*(two*a+one) ≐ num 4*(a*(a+one))+one := by ipra_ring
    unfold generator level u
    ipra_rw [pw_succ ℓ one, Common.pw_one ℓ, half, h4, factor, parts, add_zero k]
    ipra_ring
  have lower : Γ ⊢[PRAAx] le (pw two k) b := by
    ipra_rw [parts]
    exact le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul (le_refl _) (Common.one_le_of_pos vPos))
  have scaleSize : Γ ⊢[PRAAx] le (pw two (succ k)) (ℓ+one) := by
    ipra_rw [pw_succ two k, half]
    ipra_le! with [le_trans lower bSmall]
  exact generator_bound ℓ i s k u iPos square odd scaleSize residue

/-- In iPRA, an odd base (ell>1) with
(ell^{2i}=1mod 2^{s+1}), (i>0), must satisfy
(2^sle(ell+1)i). -/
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
      ipra_rw [eq_of_dvd' two_pos h0, add_comm (two * quo a two) one]
      exact (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := quo a two) two_pos).andE₂.eqTrans
        (rem_small two_pos (le_refl two))
    exact bound_from_half ℓ i s a a (a+one) half (.eqRefl _) positive (le_add_right _ _) cOdd iPos residue
  · have cOdd := le_antisymm (Order.le_of_lt_succ small) (Common.one_le_of_pos hs)
    exact bound_from_half ℓ i s a (a+one) a half (mul_comm _ _)
      (Common.pos_of_one_le (le_add_left one a)) (le_refl _) cOdd iPos residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddPrimePowerBound
