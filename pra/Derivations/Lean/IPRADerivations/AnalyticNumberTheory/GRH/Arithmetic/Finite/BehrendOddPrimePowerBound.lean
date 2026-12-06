import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendDyadicGenerator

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
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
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
  refine .orE (lt_or_le (succ k) s) ?_ ?_
  · let Δ := lt (succ k) s :: Γ
    have less : Δ ⊢[PRAAx] lt (succ k) s := Prf.hyp0
    have split : Δ ⊢[PRAAx] s ≐ succ k+j := eq_add_of_le (le_of_lt less)
    have exponent : Δ ⊢[PRAAx] succ s ≐ succ (succ (k+j)) := by
      ipra_lc natEq split
    have move : Δ ⊢[PRAAx] pw two (succ s) ≐ M :=
      (congrPw (.eqRefl two) exponent).eqTrans (level_power k j).eqSymm
    have power : Δ ⊢[PRAAx] pw g i ≐ pw ℓ (two*i) :=
      (congrPw square.wk.eqSymm (.eqRefl i)).eqTrans (pw_mul ℓ two i)
    have h : Δ ⊢[PRAAx] rem (pw g i) M ≐ rem one M :=
      (congrAp2 remF power move.eqSymm).eqTrans
        (residue.wk.eqTrans (congrAp2 remF (.eqRefl one) move))
    have mPos : Δ ⊢[PRAAx] M ≐ succ (pred M) :=
      Common.pos_of_one_le (le_congr (.eqRefl _) move (pw_one_le Common.one_le_two (succ s)))
    have divides := order_dvd_of_pow (generator_coprime k u j) mPos h
    have size := dvd_le' (pow_pos j) (dvd_congr_left (order_at_level k u j odd.wk) divides)
      (Common.pos_of_one_le iPos.wk)
    exact le_congr ((congrPw (.eqRefl two) split).eqTrans (pw_add two (succ k) j)).eqSymm (.eqRefl _)
      (Common.mul_le_mul factorSize.wk size)
  · exact le_trans (le_trans (pw_le_pw_exp Common.one_le_two Prf.hyp0) factorSize.wk)
      (le_congr (Common.mul_one_right (ℓ+one)) (.eqRefl _)
        (Common.mul_le_mul (le_refl (ℓ+one)) iPos.wk))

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
  have hSquare : Γ ⊢[PRAAx] pw ℓ two ≐ ℓ*ℓ :=
    (pw_succ ℓ one).eqTrans (congrMul (Common.pw_one ℓ) (.eqRefl ℓ))
  have square : Γ ⊢[PRAAx] pw ℓ two ≐ generator k u := by
    refine hSquare.eqTrans ((congrMul half half).eqTrans ?_)
    unfold generator level u
    have placePow : Γ ⊢[PRAAx] pw two (k+zero) ≐ pw two k :=
      congrPw (.eqRefl two) (add_zero k)
    ipra_lc 𝔞 ((two : PTm n)*two) * natEq factor +
      𝔞 ((two : PTm n)*two) * 𝔞 c * natEq parts -
      𝔞 ((two : PTm n)*two) * 𝔞 v * 𝔞 c * natEq placePow
  have lower : Γ ⊢[PRAAx] le (pw two k) b :=
    le_congr (Common.mul_one_right (pw two k)) parts.eqSymm
      (Common.mul_le_mul (le_refl _) (Common.one_le_of_pos vPos))
  have scaleSize : Γ ⊢[PRAAx] le (pw two (succ k)) (ℓ+one) := by
    have left := (pw_succ (Γ := Γ) two k).eqTrans (mul_comm _ _)
    have right : Γ ⊢[PRAAx] two*(a+one) ≐ ℓ+one := by
      ipra_lc -natEq half
    exact le_congr left.eqSymm right (mul_le_mul_left two (le_trans lower bSmall))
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
    refine .orE (zero_or_succ a) ?_ Prf.hyp0
    have hz : ((a ≐ zero) :: Γ) ⊢[PRAAx] ℓ ≐ one := by
      ipra_lc natEq half.wk + 𝔞 (two : PTm n) * natEq (Prf.hyp0 (Γ := Γ) (φ := a ≐ zero))
    exact not_succ_le_self one _ (le_congr (.eqRefl _) hz ℓLarge.wk)
  have small := (div_mod (Γ := Γ) a one).andE₂
  refine .orE (zero_or_succ (rem a two)) ?_ ?_
  · let Δ := (rem a two ≐ zero) :: Γ
    have q : Δ ⊢[PRAAx] a ≐ two*quo a two := eq_of_dvd' two_pos Prf.hyp0
    have next : Δ ⊢[PRAAx] a+one ≐ one+two*quo a two :=
      (congrAdd q (.eqRefl one)).eqTrans (add_comm _ _)
    have cOdd : Δ ⊢[PRAAx] rem (a+one) two ≐ one :=
      (congrAp2 remF next (.eqRefl two)).eqTrans
        ((LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := quo a two) two_pos).andE₂.eqTrans
          (rem_small two_pos (le_refl two)))
    exact bound_from_half ℓ i s a a (a+one) half.wk (.eqRefl _) positive.wk (le_add_right _ _) cOdd iPos.wk residue.wk
  · have cOdd := le_antisymm (Order.le_of_lt_succ small.wk) (Common.one_le_of_pos Prf.hyp0)
    have nextPos : Γ ⊢[PRAAx] a+one ≐ succ (pred (a+one)) :=
      Common.pos_of_one_le (le_add_left one a)
    exact bound_from_half ℓ i s a (a+one) a half.wk (mul_comm _ _) nextPos.wk (le_refl _) cOdd iPos.wk residue.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddPrimePowerBound
