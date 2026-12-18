import IPRADerivations.Analysis.Polynomials.Valuations.GaussValuationSpecialization
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.SubstCommand

/-!
# Summing a distance-dependent error about a chosen index

If changing F to G costs c at index a and costs at most E(k) at
distance k+1 on either side, the total cost is bounded by c plus
the two prefix sums of E. The entries may have infinite valuation.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.SymmetricLoss

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {F G E : PTm 2} {x y z a b k c U V W X Y Z : PTm n}

theorem swap (U V W : PTm n) :
    Γ ⊢[PRAAx] valEq (valAdd (valAdd U V) W) (valAdd (valAdd U W) V) :=
  valEq_trans (valAdd_assoc _ _ _) (valEq_trans
    (valAdd_congr (valEq_refl _) (valAdd_comm _ _)) (valEq_symm (valAdd_assoc _ _ _)))

theorem pair (a : Γ ⊢[PRAAx] valLE U (valAdd V W)) (b : Γ ⊢[PRAAx] valLE X (valAdd Y Z)) :
    Γ ⊢[PRAAx] valLE (valAdd U X) (valAdd (valAdd V Y) (valAdd W Z)) :=
  valLE_trans (valAdd_mono a b) (valLE_trans (valAdd_assoc _ _ _).andE₂
    (valLE_trans (valAdd_mono (swap _ _ _).andE₁ (valLE_refl _)) (valAdd_assoc _ _ _).andE₁))

private theorem peel (a : Γ ⊢[PRAAx] valLE (valAdd U (valAdd X Z)) (valAdd V W))
    (b : Γ ⊢[PRAAx] valLE Y (valAdd c Z)) :
    Γ ⊢[PRAAx] valLE (valAdd (valAdd U Y) X) (valAdd (valAdd V c) W) := by
  refine valLE_trans (swap _ _ _).andE₁ (valLE_trans (valAdd_mono (valLE_refl _) b) ?_)
  refine valLE_trans (valAdd_assoc _ _ _).andE₂ (valLE_trans (swap _ _ _).andE₁ ?_)
  exact valLE_trans (valAdd_mono (valLE_trans (valAdd_assoc _ _ _).andE₁ a)
    (valLE_refl _)) (swap _ _ _).andE₁

def left (F G E : PTm 2) (x y z a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶ valLE (inst2 F (var 0) (Syn.shift x))
    (valAdd (inst2 G (var 0) (Syn.shift y))
      (inst2 E (monus (Syn.shift a) (succ (var 0))) (Syn.shift z))))
ipra_subst left [subst_valLE,subst_valAdd,subst_inst2,Syn.subst_shift,Syn.shift_subst]

def right (F G E : PTm 2) (x y z a b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    valLE (inst2 F (succ (Syn.shift a)+var 0) (Syn.shift x))
      (valAdd (inst2 G (succ (Syn.shift a)+var 0) (Syn.shift y)) (inst2 E (var 0) (Syn.shift z))))
ipra_subst right [subst_valLE,subst_valAdd,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem left_step (h : Γ ⊢[PRAAx] left F G E x y z a) (hk : Γ ⊢[PRAAx] lt k a)
    (ih : Γ ⊢[PRAAx] valLE (valAdd (valSum F k x) (valSum E (monus a k) z))
      (valAdd (valSum G k y) (valSum E a z))) :
    Γ ⊢[PRAAx] valLE (valAdd (valSum F (succ k) x) (valSum E (monus a (succ k)) z))
      (valAdd (valSum G (succ k) y) (valSum E a z)) := by
  ipra_specialize h at k as e with [hk] using [left,subst_valLE,subst_valAdd,subst_inst2]
  ipra_rw [Common.monus_succ_of_lt hk,valSum_succ] at ih using [subst_valLE,subst_valAdd,subst_valSum]
  ipra_rw [valSum_succ,valSum_succ] using [subst_valLE,subst_valAdd]
  exact peel ih e

private theorem left_partial (k : PTm n) (h : Γ ⊢[PRAAx] left F G E x y z a) :
    Γ ⊢[PRAAx] le k a ⟶ valLE (valAdd (valSum F k x) (valSum E (monus a k) z))
      (valAdd (valSum G k y) (valSum E a z)) := by
  ipra_induct k (⟨le_QF _ _,valLE_QF _ _⟩) using [subst_valLE,subst_valAdd,subst_valSum]
  · apply Prf.impI
    ipra_rw [monus_zero,valSum_zero,valSum_zero] using [subst_valLE,subst_valAdd,subst_valSum]
    exact valLE_refl _
  · ipra_step [ih] with [h] using [subst_left,subst_valLE,subst_valAdd,subst_valSum]
    exact .impI (left_step h.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0)))

theorem left_sum (h : Γ ⊢[PRAAx] left F G E x y z a) :
    Γ ⊢[PRAAx] valLE (valSum F a x) (valAdd (valSum G a y) (valSum E a z)) :=
  valLE_trans (valAdd_le_left _ _) ((left_partial a h).impE (le_refl _))

private theorem right_step (h : Γ ⊢[PRAAx] right F G E x y z a b) (hk : Γ ⊢[PRAAx] lt k b)
    (ih : Γ ⊢[PRAAx] valLE (valSum F (succ a+k) x)
      (valAdd (valSum G (succ a+k) y) (valAdd c (valSum E k z)))) :
    Γ ⊢[PRAAx] valLE (valSum F (succ a+succ k) x)
      (valAdd (valSum G (succ a+succ k) y) (valAdd c (valSum E (succ k) z))) := by
  ipra_specialize h at k as e with [hk] using [right,subst_valLE,subst_valAdd,subst_inst2]
  ipra_rw [add_succ,valSum_succ,valSum_succ,valSum_succ] using [subst_valLE,subst_valAdd,subst_valSum]
  exact valLE_trans (pair ih e) (valAdd_mono (valLE_refl _) (valAdd_assoc _ _ _).andE₁)

theorem right_sum (h : Γ ⊢[PRAAx] right F G E x y z a b)
    (start : Γ ⊢[PRAAx] valLE (valSum F (succ a) x) (valAdd (valSum G (succ a) y) c)) :
    Γ ⊢[PRAAx] valLE (valSum F (succ a+b) x)
      (valAdd (valSum G (succ a+b) y) (valAdd c (valSum E b z))) := by
  ipra_induct_upto b (valLE_QF _ _) using [subst_valLE,subst_valAdd,subst_valSum]
  · ipra_rw [add_zero] using [subst_valLE,subst_valAdd,subst_valSum]
    exact valLE_trans start (valAdd_mono (valLE_refl _) (valAdd_le_left _ _))
  · ipra_step [ih,hk] with [h] using [subst_right,subst_valLE,subst_valAdd,subst_valSum]
    exact right_step h hk ih

theorem sum_bound (l : Γ ⊢[PRAAx] left F G E x y z a)
    (middle : Γ ⊢[PRAAx] valLE (inst2 F a x) (valAdd (inst2 G a y) c))
    (r : Γ ⊢[PRAAx] right F G E x y z a b) :
    Γ ⊢[PRAAx] valLE (valSum F (succ a+b) x)
      (valAdd (valSum G (succ a+b) y) (valAdd (valAdd (valSum E a z) c) (valSum E b z))) := by
  refine right_sum r ?_
  ipra_rw [valSum_succ,valSum_succ] using [subst_valLE,subst_valAdd]
  exact pair (left_sum l) middle

#print axioms sum_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.SymmetricLoss
