import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixKernel
import IPRADerivations.Foundations.RadixInsert

/-! # Coincidence of two pairings

The two pairings coincide modulo q exactly when the difference lies
in the kernel. Only the nonvanishing argument needs canonical inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q k x y : PTm n}

open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)

theorem minus_self (k y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] minusVec q k y y ≐ zero := by
  refine digit_ext hq (minusVec_lt _ _ _ hq) (pw_one_le hq k) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_minusVec]
  exact (minusVec_at _ _ hq hi).eqTrans ((offset_zero _ hq).eqTrans (digit_zero _ _).eqSymm)

private theorem inverse_of_sum {a b : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a q) (h : Γ ⊢[PRAAx] rem (a + b) q ≐ zero) :
    Γ ⊢[PRAAx] a ≐ offset b q :=
  (offset_unique hq ha ((congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans h)).eqSymm

private theorem difference_bit {a b c : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q)
    (h : Γ ⊢[PRAAx] rem (b + c) q ≐ zero) :
    Γ ⊢[PRAAx] eqb a b ≐ eqb zero (rem (a + c) q) := by
  have inv := inverse_of_sum hq hb h
  have sw : Γ ⊢[PRAAx] eqb a b ≐ eqb b a := congrMonus (.eqRefl one) (add_comm _ _)
  refine sw.eqTrans ((Common.congrEqb inv (.eqRefl a)).eqTrans ?_)
  exact (offset_test c hq ha).eqTrans
    (Common.congrEqb (.eqRefl _) (congrAp2 remF (add_comm _ _) (.eqRefl _)))

theorem difference_zero (k i x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] eqb (rem (dot q k i x) q) (rem (dot q k i y) q) ≐
      eqb zero (rem (dot q k i (minusVec q k x y)) q) := by
  have pos := Common.pos_of_one_le hq
  have e := (dot_plus_right k i y (negVec q k y) hq).eqSymm
  have z : Γ ⊢[PRAAx] dot q k i (minusVec q k y y) ≐ zero := by
    ipra_rw [minus_self k y hq,dot_zero] using [subst_dot]
  have e := e.eqTrans ((congrAp2 remF z (.eqRefl q)).eqTrans (rem_zero q))
  have h := difference_bit hq (div_mod_at (x := dot q k i x) pos).andE₂
    (div_mod_at (x := dot q k i y) pos).andE₂ e
  exact h.eqTrans (Common.congrEqb (.eqRefl _) (dot_plus_right k i x (negVec q k y) hq).eqSymm)

theorem difference_ne (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) (hy : Γ ⊢[PRAAx] lt y (pw q k))
    (ne : Γ ⊢[PRAAx] neg (y ≐ x)) :
    Γ ⊢[PRAAx] neg (minusVec q k x y ≐ zero) := by
  unfold neg
  ipra_enter [e] with [hq,hx,hy,ne]
  refine ne.impE (digit_ext hq hy hx ?_)
  ipra_enter [hi] with [hq,e] using [subst_digit,subst_minusVec]
  have d := minusVec_at (Syn.shift x) (Syn.shift y) hq hi
  ipra_rw [e,digit_zero] at d using [subst_digit]
  have pos := Common.pos_of_one_le hq
  exact (inverse_of_sum hq (div_mod_at pos).andE₂ (offset_zero _ hq)).eqTrans
    (inverse_of_sum hq (div_mod_at pos).andE₂ d.eqSymm).eqSymm

#print axioms difference_zero
#print axioms difference_ne

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
