import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.RadixInsert
import IPRADerivations.Foundations.RadixUniqueness

/-! # Cyclic addition in one coordinate of a radix word

Adding a shift to one digit modulo the radix has period dividing the radix.
Shifts at distinct coordinates commute, even on inputs with extra high digits. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.RadixRotation

open_ipra
open RuntimePermutationWords (digit subst_digit)
open RadixInsert (insert subst_insert insert_lt digit_insert digit_other)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d f i j t x : PTm n}

def turn (d f i t x : PTm n) := insert d f x i (rem (digit d x i + t) d)

ipra_subst turn [subst_digit,subst_insert]

theorem turn_lt (f i t x : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (turn d f i t x) (pw d f) :=
  insert_lt _ _ _ _ hd

theorem turn_digit (t x : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] digit d (turn d f i t x) i ≐ rem (digit d x i + t) d :=
  digit_insert _ hd hi (div_mod_at (Common.pos_of_one_le hd)).andE₂

theorem turn_other (j t x : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] digit d (turn d f j t x) i ≐ digit d x i :=
  digit_other _ _ _ hd hi ne

private theorem digits_equal {y : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] lt x (pw d f)) (hy : Γ ⊢[PRAAx] lt y (pw d f))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      digit (Syn.shift d) (Syn.shift x) (var 0) ≐ digit (Syn.shift d) (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] x ≐ y :=
  eq_of_digits d f x y hd hx hy (h.allOpen.wk.impE .hyp0)

private theorem turn_fixed (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f)
    (hx : Γ ⊢[PRAAx] lt x (pw d f)) (ht : Γ ⊢[PRAAx] rem (digit d x i + t) d ≐ digit d x i) :
    Γ ⊢[PRAAx] turn d f i t x ≐ x := by
  refine digits_equal hd (turn_lt _ _ _ _ hd) hx ?_
  ipra_enter [hk] with [hd,hi,ht] using [subst_digit,subst_turn]
  ipra_scope k sh Δ shifting [i]
  ipra_cases (eq_or_ne k i') as [e,ne] with [hd,hi,hk,ht]
  · ipra_rw [e] using [subst_digit,k]
    exact (turn_digit _ _ hd hi).eqTrans ht
  exact turn_other _ _ _ hd hk ne

theorem turn_zero (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f)
    (hx : Γ ⊢[PRAAx] lt x (pw d f)) :
    Γ ⊢[PRAAx] turn d f i zero x ≐ x := by
  refine turn_fixed hd hi hx ?_
  ipra_rw [add_zero]
  exact Division.rem_idempotent (Common.pos_of_one_le hd)

theorem turn_period (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f)
    (hx : Γ ⊢[PRAAx] lt x (pw d f)) :
    Γ ⊢[PRAAx] turn d f i d x ≐ x := by
  refine turn_fixed hd hi hx ?_
  have h := Common.pos_of_one_le hd
  exact (congrAp2 remF (congrAdd (.eqRefl _) (Common.mul_one_right d).eqSymm) (.eqRefl _)).eqTrans
    ((Division.div_mod_add_mul h).andE₂.eqTrans (Division.rem_idempotent h))

private theorem rem_step (a t : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rem (rem (a + t) d + one) d ≐ rem (a + succ t) d := by
  have h := Common.pos_of_one_le hd
  refine ChineseRemainder.rem_eq_of_eq h (k₁ := quo (a + t) d) (k₂ := zero) ?_
  ipra_lc natEq (div_mod_at (x := a + t) h).andE₁.eqSymm

theorem turn_succ (t x : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] turn d f i one (turn d f i t x) ≐ turn d f i (succ t) x := by
  refine digits_equal hd (turn_lt _ _ _ _ hd) (turn_lt _ _ _ _ hd) ?_
  ipra_enter [hk] with [hd,hi] using [subst_digit,subst_turn]
  ipra_scope k sh Δ shifting [i]
  ipra_cases (eq_or_ne k i') as [e,ne] with [hd,hi,hk]
  · ipra_rw [e] using [subst_digit,k]
    refine (turn_digit _ _ hd hi).eqTrans (Prf.eqTrans ?_ (turn_digit _ _ hd hi).eqSymm)
    exact (congrAp2 remF (congrAdd (turn_digit _ _ hd hi) (.eqRefl _)) (.eqRefl _)).eqTrans
      (rem_step _ _ hd)
  exact (turn_other _ _ _ hd hk ne).eqTrans
    ((turn_other _ _ _ hd hk ne).eqTrans (turn_other _ _ _ hd hk ne).eqSymm)

private theorem commute_digit (x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i f) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] digit d (turn d f i one (turn d f j one x)) i ≐
      digit d (turn d f j one (turn d f i one x)) i := by
  refine (turn_digit _ _ hd hi).eqTrans (Prf.eqTrans ?_ (turn_other _ _ _ hd hi ne).eqSymm)
  exact (congrAp2 remF (congrAdd (turn_other _ _ _ hd hi ne) (.eqRefl _)) (.eqRefl _)).eqTrans
    (turn_digit _ _ hd hi).eqSymm

theorem turn_commute (x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i f) (hj : Γ ⊢[PRAAx] lt j f) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] turn d f i one (turn d f j one x) ≐ turn d f j one (turn d f i one x) := by
  refine digits_equal hd (turn_lt _ _ _ _ hd) (turn_lt _ _ _ _ hd) ?_
  ipra_enter [hk] with [hd,hi,hj,ne] using [subst_digit,subst_turn]
  ipra_scope k sh Δ shifting [i,j]
  ipra_cases (eq_or_ne k i') as [e,ni] with [hd,hi,hj,hk,ne]
  · ipra_rw [e] using [subst_digit,k]
    exact commute_digit _ hd hi ne
  ipra_cases (eq_or_ne k j') as [e,nj] with [hd,hj,hk,ne,ni]
  · ipra_rw [e] using [subst_digit,k]
    exact (commute_digit _ hd hj (Order.ne_symm ne)).eqSymm
  exact ((turn_other _ _ _ hd hk ni).eqTrans (turn_other _ _ _ hd hk nj)).eqTrans
    ((turn_other _ _ _ hd hk nj).eqTrans (turn_other _ _ _ hd hk ni)).eqSymm

#print axioms turn_lt
#print axioms turn_digit
#print axioms turn_other
#print axioms turn_zero
#print axioms turn_period
#print axioms turn_succ
#print axioms turn_commute

end LeanProofs.IPRA.Foundations.RadixRotation
