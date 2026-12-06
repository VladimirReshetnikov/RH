import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealSignBits
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! Recoding an exact real character digit at a smaller even root order. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealDescendedDigit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (phi_even_at evB)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open GeneratedRealSignBits (positive negative signs_zero signs_one signs_negative)
open RawCharacterVerifier (nonzeroT)
open RawExponentTableProgram (totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev half (H : PTm n) : PTm n := quo H two

/-- Keep zero and the identity, and encode the negative sign at the
half-turn of the target order. -/
def atOrder (H d : PTm n) : PTm n := positive d+succ (half H)*negative d

ipra_subst atOrder [GeneratedRealSignBits.subst_positive,GeneratedRealSignBits.subst_negative,
  subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

/-- For a level at least three the totient contributes an exact half-turn. -/
theorem totient_half_turn (Q : PTm n) (hQ : Γ ⊢[PRAAx] le (num 3) Q) :
    Γ ⊢[PRAAx] totientT Q ≐ two*half (totientT Q) := by
  have twoPos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) := Common.succ_pos one
  exact eq_of_dvd' twoPos (dvd_of_eq' twoPos (phi_even_at hQ))

private theorem half_positive (H : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (even : Γ ⊢[PRAAx] H ≐ two*half H) : Γ ⊢[PRAAx] le one (half H) := by
  refine (zero_or_succ (half H)).orE ?_ (Common.one_le_of_pos Prf.hyp0)
  exact .botE _ (succ_ne_zero' _ (hH.wk.eqSymm.eqTrans
    (even.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)))))

private theorem half_lt (H : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (even : Γ ⊢[PRAAx] H ≐ two*half H) : Γ ⊢[PRAAx] lt (half H) H :=
  le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] half H+half H ≐ two*half H).eqTrans even.eqSymm)
    (add_le_add_right (half H) (half_positive H hH even))

theorem at_order_zero (H d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ zero) : Γ ⊢[PRAAx] atOrder H d ≐ zero := by
  have tags := signs_zero hd
  exact (congrAdd tags.andE₁ (congrMul (.eqRefl _) tags.andE₂)).eqTrans (by ipra_ring)

theorem at_order_one (H d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ one) : Γ ⊢[PRAAx] atOrder H d ≐ one := by
  have tags := signs_one hd
  exact (congrAdd tags.andE₁ (congrMul (.eqRefl _) tags.andE₂)).eqTrans (by ipra_ring)

theorem at_order_half (H d : PTm n) (h0 : Γ ⊢[PRAAx] neg (d ≐ zero)) (h1 : Γ ⊢[PRAAx] neg (d ≐ one)) :
    Γ ⊢[PRAAx] atOrder H d ≐ succ (half H) := by
  have tags := signs_negative h0 h1
  exact (congrAdd tags.andE₁ (congrMul (.eqRefl _) tags.andE₂)).eqTrans (by ipra_ring)

theorem at_order_negative (H d : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (even : Γ ⊢[PRAAx] H ≐ two*half H) (hd : Γ ⊢[PRAAx] lt one d) :
    Γ ⊢[PRAAx] lt one (atOrder H d) :=
  lt_congr (.eqRefl _) (at_order_half H d
    (Order.ne_symm (Common.ne_of_lt (lt_of_le_of_lt (zero_le one) hd)))
    (Order.ne_symm (Common.ne_of_lt hd))).eqSymm
    (Order.lt_succ_of_le (half_positive H hH even))

/-- Lowering the order preserves support, and the digit fits the new radix. -/
theorem at_order_guard (H d : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (even : Γ ⊢[PRAAx] H ≐ two*half H) :
    Γ ⊢[PRAAx] (nonzeroT (atOrder H d) ≐ nonzeroT d) ⋏ lt (atOrder H d) (succ H) := by
  refine .orE (eq_or_ne d zero) ?_ ?_
  · have hd : (d ≐ zero)::Γ ⊢[PRAAx] d ≐ zero := Prf.hyp0
    have e := at_order_zero H d hd
    exact .andI ((Common.eqb_compl_zero_of_eq e).eqTrans (Common.eqb_compl_zero_of_eq hd).eqSymm)
      (lt_congr e.eqSymm (.eqRefl _) (zero_lt_succ H))
  · let Δ := neg (d ≐ zero)::Γ
    have h0 : Δ ⊢[PRAAx] neg (d ≐ zero) := Prf.hyp0
    refine .orE (eq_or_ne (Γ := Δ) d one) ?_ ?_
    · have e := at_order_one (Γ := (d ≐ one)::Δ) H d Prf.hyp0
      have pos : (d ≐ one)::Δ ⊢[PRAAx] neg (atOrder H d ≐ zero) :=
        .impI (succ_ne_zero' _ (e.wk.eqSymm.eqTrans Prf.hyp0))
      exact .andI ((Common.eqb_compl_one_of_ne pos).eqTrans (Common.eqb_compl_one_of_ne h0.wk).eqSymm)
        (lt_congr e.eqSymm (.eqRefl _) (Order.lt_succ_of_le (Common.one_le_of_pos hH.wk.wk)))
    · let E := neg (d ≐ one)::Δ
      have e := at_order_half (Γ := E) H d h0.wk Prf.hyp0
      have pos : E ⊢[PRAAx] neg (atOrder H d ≐ zero) :=
        .impI (succ_ne_zero' _ (e.wk.eqSymm.eqTrans Prf.hyp0))
      exact .andI ((Common.eqb_compl_one_of_ne pos).eqTrans (Common.eqb_compl_one_of_ne h0.wk).eqSymm)
        (lt_congr e.eqSymm (.eqRefl _) (Order.succ_le_succ (half_lt H hH.wk.wk even.wk.wk)))

/-- An original unit digit of order dividing two is the exact uplift
of its recoded digit. The scale is the ratio of the two root orders. -/
theorem unit_uplift (H h v d : PTm n)
    (smallEven : Γ ⊢[PRAAx] h ≐ two*half h) (order : Γ ⊢[PRAAx] H ≐ h*v)
    (h0 : Γ ⊢[PRAAx] neg (d ≐ zero))
    (real : Γ ⊢[PRAAx] monus d one ≐ zero ⋎ monus d one+monus d one ≐ H) :
    Γ ⊢[PRAAx] d ≐ succ (monus (atOrder h d) one*v) := by
  let a := half h
  let e := monus d one
  refine .orE (eq_or_ne d one) ?_ ?_
  · have same := (congrMonus (at_order_one (Γ := (d ≐ one)::Γ) h d Prf.hyp0) (.eqRefl one)).eqTrans (monus_self _)
    exact Prf.hyp0.eqTrans (congrSucc ((congrMul same (.eqRefl _)).eqTrans (zero_mul _))).eqSymm
  · let Δ := neg (d ≐ one)::Γ
    have hn : Δ ⊢[PRAAx] neg (d ≐ one) := Prf.hyp0
    have decode : Δ ⊢[PRAAx] d ≐ succ e := (eq_monus_one_add_one h0.wk).eqTrans (succ_eq_add_one e).eqSymm
    have doubled : Δ ⊢[PRAAx] e+e ≐ H := real.wk.orE
      (.botE _ (.impE hn.wk (decode.wk.eqTrans (congrSucc Prf.hyp0)))) Prf.hyp0
    have scale : Δ ⊢[PRAAx] e ≐ a*v := by
      apply Common.two_mul_cancel
      ipra_lc natEq doubled + natEq order.wk + 𝔞 v*natEq smallEven.wk
    have recode : Δ ⊢[PRAAx] monus (atOrder h d) one ≐ a :=
      (congrMonus (at_order_half h d h0.wk hn) (.eqRefl _)).eqTrans
        ((succ_monus_succ _ _).eqTrans (monus_zero _))
    exact decode.eqTrans (congrSucc (scale.eqTrans (congrMul recode.eqSymm (.eqRefl _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealDescendedDigit
