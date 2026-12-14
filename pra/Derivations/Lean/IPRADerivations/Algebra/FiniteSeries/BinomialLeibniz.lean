import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Combinatorics.BinomialIdentities

/-! # Leibniz rule for binomial convolution

Pascal's recurrence splits each interior term of row m+1 between
two copies of row m. Their outermost terms occur just once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_swap (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F A B) C ≐ coeffAdd q F (coeffAdd q F A C) B :=
  (add_assoc_vec _ _ _ _ _ hq).eqTrans
    ((sum_congr _ _ (.eqRefl _) (add_comm_vec _ _ _ _)).eqTrans (add_assoc_vec _ _ _ _ _ hq).eqSymm)

private theorem adjacent_prefix (f g u : PTm 2) (q F m x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (first : Γ ⊢[PRAAx] inst2 f zero x ≐ inst2 u zero z)
    (inner : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐ coeffAdd (Syn.shift q) (Syn.shift F)
        (inst2 g (var 0) (Syn.shift y)) (inst2 u (succ (var 0)) (Syn.shift z)))) :
    Γ ⊢[PRAAx] coeffSum f q F (succ m) x ≐
      coeffAdd q F (coeffSum g q F m y) (coeffSum u q F (succ m) z) := by
  ipra_induct_upto m using [subst_coeffSum,subst_coeffAdd]
  · refine (coeff_sum_succ f _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (coeff_sum_zero _ _ _ _) first).eqTrans ?_
    refine Prf.eqTrans ?_ (sum_congr _ _ (coeff_sum_zero g _ _ _).eqSymm (.eqRefl _))
    refine Prf.eqTrans ?_ (empty_add_fold u _ _ _ _ hq).eqSymm
    exact (sum_congr _ _ (coeff_sum_zero _ _ _ _).eqSymm (.eqRefl _)).eqTrans
      (coeff_sum_succ u _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_coeffSum,subst_coeffAdd]
    refine (coeff_sum_succ f _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ ih (inner.allOpen.wk2.impE hi)).eqTrans ?_
    refine (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans ?_
    refine (sum_congr _ _ (add_swap _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
    exact (add_assoc_vec _ _ _ _ _ hq).eqTrans
      (sum_congr _ _ (coeff_sum_succ g _ _ _ _).eqSymm (coeff_sum_succ u _ _ _ _).eqSymm)

/-- Sum a row formed by adding two rows offset by one position. -/
theorem fold_adjacent (f g u : PTm 2) (q F m x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (first : Γ ⊢[PRAAx] inst2 f zero x ≐ inst2 u zero z)
    (last : Γ ⊢[PRAAx] inst2 f (succ m) x ≐ inst2 g m y)
    (inner : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐ coeffAdd (Syn.shift q) (Syn.shift F)
        (inst2 g (var 0) (Syn.shift y)) (inst2 u (succ (var 0)) (Syn.shift z)))) :
    Γ ⊢[PRAAx] coeffSum f q F (succ (succ m)) x ≐
      coeffAdd q F (coeffSum g q F (succ m) y) (coeffSum u q F (succ m) z) := by
  refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ (adjacent_prefix _ _ _ _ _ _ _ _ _ hq first inner) last).eqTrans ?_
  exact (add_swap _ _ _ _ _ hq).eqTrans (sum_congr _ _ (coeff_sum_succ _ _ _ _ _).eqSymm (.eqRefl _))

private def shiftedPrefix (f u : PTm 2) (A U m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    inst2 f (succ (var 0)) (Syn.shift A) ≐ inst2 u (var 0) (Syn.shift U))
omit [Coefficients] in
ipra_subst shiftedPrefix [subst_inst2,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem shifted_prefix_at {f u : PTm 2} {A U m i : PTm n}
    (h : Γ ⊢[PRAAx] shiftedPrefix f u A U m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 f (succ i) A ≐ inst2 u i U := by
  ipra_elim h at i with [hi] using [shiftedPrefix,subst_inst2]

private theorem weight_congr (q F : PTm n) {a b A B : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ b) (hA : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b B := by
  ipra_rw [ha,hA] using [subst_coeffScale]

theorem binomial_leibniz (f g u v : PTm 2) (q F R S A B U V m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (left : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 f (succ (var 0)) (Syn.shift A) ≐ inst2 u (var 0) (Syn.shift U)))
    (right : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 g (succ (var 0)) (Syn.shift B) ≐ inst2 v (var 0) (Syn.shift V))) :
    Γ ⊢[PRAAx] binomialConvolution f g q F R S A B (succ m) ≐
      coeffAdd q F (binomialConvolution u g q F R S U B m) (binomialConvolution f v q F R S A V m) := by
  change Γ ⊢[PRAAx] shiftedPrefix g v B V m at right
  unfold binomialConvolution
  refine fold_adjacent _ _ _ _ _ _ _ _ _ hq ?_ ?_ ?_
  · have w := (binom_zero' (Γ := Γ) (succ m)).eqTrans (binom_zero' m).eqSymm
    have e := (monus_zero (Γ := Γ) (succ m)).eqTrans (congrSucc (monus_zero m).eqSymm)
    refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
    exact weight_congr _ _ w (mul_pair_congr _ _ _ _ (.eqRefl _)
      ((congrInst2 g e (.eqRefl _)).eqTrans (shifted_prefix_at right (Common.monus_le_self _ _))))
  · have w := (binom_self' (Γ := Γ) (succ m)).eqTrans (binom_self' m).eqSymm
    refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
    exact weight_congr _ _ w (mul_pair_congr _ _ _ _ (shifted_prefix_at left (le_refl _))
      (congrInst2 g (succ_monus_succ _ _) (.eqRefl _)))
  · ipra_enter [hi] with [hq,right] using [subst_crossData,subst_shiftedPrefix]
    ipra_scope i sh Δ shifting [m]
    have l := left.allOpen.wk.impE (le_of_lt hi)
    have r := (congrInst2 g (Common.monus_succ_of_lt hi) (.eqRefl _)).eqTrans
      (shifted_prefix_at right (Common.monus_le_self m' (succ i)))
    refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (weight_congr _ _ (pascal_at hi)
      (mul_pair_congr _ _ _ _ (.eqRefl _) (congrInst2 g (succ_monus_succ _ _) (.eqRefl _)))).eqTrans ?_
    refine (scalar_add_vec _ _ _ _ _ hq).eqTrans ?_
    exact sum_congr _ _
      ((scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ l (.eqRefl _))).eqTrans
        (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
      ((scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) r)).eqTrans
        (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms fold_adjacent
#print axioms binomial_leibniz

end LeanProofs.IPRA.Algebra.FiniteSeries
