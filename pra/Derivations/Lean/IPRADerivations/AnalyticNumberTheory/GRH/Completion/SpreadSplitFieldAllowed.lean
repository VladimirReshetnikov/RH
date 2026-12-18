import IPRADerivations.Algebra.FiniteFields.Words.ProperFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldCensus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelCriterion

/-! # Every primitive label of degree at least two is allowed

An irreducible word cannot be a product with a linear factor, or
with two copies of a positive-degree factor. The exact exclusion
criterion already handles the out-of-range padding of the list. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open WordField (valid subst_valid no_proper_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r w M e a b : PTm n}

theorem avoids_of_field (h : Γ ⊢[PRAAx] valid p (succ r) w)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (M : PTm n) :
    Γ ⊢[PRAAx] avoids p r M w := by
  have room : Γ ⊢[PRAAx] le (one+r) (succ r) := by ipra_le!
  unfold avoids neg
  ipra_enter [ha,hb,_bad,eq] with [h,hd,room] using
    [subst_valid,subst_restricted,subst_linear,subst_fullWord]
  exact no_proper_product h (le_refl one) hd room
    (lt_congr (.eqRefl _) (pw_one _).eqSymm ha) (full_lt (WordField.base h) hb) eq

private theorem no_repetition (h : Γ ⊢[PRAAx] valid p (succ r) w)
    (he : Γ ⊢[PRAAx] le one e) (fit : Γ ⊢[PRAAx] le (e+e) (succ r))
    (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hb : Γ ⊢[PRAAx] lt b (pw p (monus (succ r) (e+e))))
    (eq : Γ ⊢[PRAAx] repeated p r e (monus (succ r) (e+e)) a b ≐ fullWord p (succ r) w) :
    Γ ⊢[PRAAx] Fm.bot := by
  let f := e+monus (succ r) (e+e)
  have room : Γ ⊢[PRAAx] le (e+f) (succ r) := by
    have dims := eq_add_of_le fit
    ipra_le! with [dims] using [f]
  have small : Γ ⊢[PRAAx] lt e (succ r) := by ipra_le! with [he,fit]
  have width : Γ ⊢[PRAAx] lt f (succ (succ r)) :=
    Order.succ_le_succ (le_trans (le_add_left _ _) room)
  exact no_proper_product h he small room ha
    (pmul_full_low (WordField.base h) ha hb (le_refl _) width)
    ((pmul_assoc _ _ _ _ _ (WordField.pos h)).eqSymm.eqTrans eq)

theorem squarefree_of_field (h : Γ ⊢[PRAAx] valid p (succ r) w) :
    Γ ⊢[PRAAx] squarefree p r w := by
  unfold squarefree neg
  ipra_enter [he,fit,ha,hb,eq] with [h] using [subst_valid,subst_repeated,subst_fullWord]
  exact no_repetition h he fit ha hb eq

theorem allowed_of_field (h : Γ ⊢[PRAAx] valid p (succ r) w)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] allowed p r M w :=
  allowed_of_free _ _ _ _ (WordField.base h) hm h.andE₂.andE₂.andE₁
    (avoids_of_field h hd M) (squarefree_of_field h)

theorem Primitive.allowed_of_selected (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M)
    (hw : Γ ⊢[PRAAx] selected p (succ r) w) :
    Γ ⊢[PRAAx] allowed p r M w :=
  allowed_of_field (primitive_at hp (le_trans Common.one_le_two hd) hw).andE₁ hd hm

#print axioms allowed_of_field
#print axioms Primitive.allowed_of_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
