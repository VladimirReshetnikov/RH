import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Products and powers with exponents in a single residue class

The Cauchy product adds the two classes. In particular, if A only
has terms in degrees congruent to one modulo m, then A^e only has
terms in degrees congruent to e, including at e = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def congruenceSupport (q F N m a A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (rem (var 0) (Syn.shift m) ≐ rem (Syn.shift a) (Syn.shift m)) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst congruenceSupport [Syn.subst_shift,Syn.shift_subst,rem,subst_entry,subst_coeffZero]

theorem congruence_support_at (q F N m a A i : PTm n)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A) (hi : Γ ⊢[PRAAx] lt i N)
    (diff : Γ ⊢[PRAAx] neg (rem i m ≐ rem a m)) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim hA at i with [hi,diff] using [congruenceSupport,rem,subst_entry,subst_coeffZero]

theorem congruence_part_support (q F N m a A : PTm n) :
    Γ ⊢[PRAAx] congruenceSupport q F N m a (congruencePart q F N m a A) := by
  unfold congruenceSupport
  ipra_enter [hi,diff] using [subst_congruencePart]
  exact congruence_part_drop _ _ _ _ _ _ _ hi diff

theorem congruence_support_rescale (q F R S N m a P A : PTm n)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A) :
    Γ ⊢[PRAAx] congruenceSupport q F N m a (jetRescale q F R S N P A) := by
  unfold congruenceSupport
  ipra_enter [hi,diff] with [hA] using [subst_congruenceSupport,subst_jetRescale]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (congruence_support_at _ _ _ _ _ _ _ hA hi diff)).eqTrans
    (empty_product _ _ _ _ _)

omit [Coefficients] in
private theorem congruence_diagonal (m a b j i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] le i j) (left : Γ ⊢[PRAAx] rem i m ≐ rem a m)
    (right : Γ ⊢[PRAAx] rem (monus j i) m ≐ rem b m) :
    Γ ⊢[PRAAx] rem j m ≐ rem (a+b) m := by
  have pos := Common.pos_of_one_le hm
  refine rem_eq_of_eq pos (k₁ := quo a m + quo b m) (k₂ := quo i m + quo (monus j i) m) ?_
  ipra_lc natEq (eq_add_of_le hi) + natEq (eq_add_quo_of_rem_eq pos left) +
    natEq (eq_add_quo_of_rem_eq pos right)

private theorem congruence_pair (q F R S N m a b A B j i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A)
    (hB : Γ ⊢[PRAAx] congruenceSupport q F N m b B)
    (hj : Γ ⊢[PRAAx] lt j N) (diff : Γ ⊢[PRAAx] neg (rem j m ≐ rem (a+b) m))
    (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] coeffMul q F R S (entry A i) (entry B (monus j i)) ≐ coeffZero q F := by
  ipra_cases (eq_or_ne (rem i m) (rem a m)) as [same,miss] with [hm,hA,hB,hj,diff,hi]
  · have off : _ ⊢[PRAAx] neg (rem (monus j i) m ≐ rem b m) :=
      .impI (diff.wk.impE (congruence_diagonal _ _ _ _ _ hm.wk hi.wk same.wk .hyp0))
    have z := congruence_support_at _ _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self j i) hj) off
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)
  · have z := congruence_support_at _ _ _ _ _ _ _ hA (lt_of_le_of_lt hi hj) miss
    exact (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem congruence_support_mul (q F R S N m a b A B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A)
    (hB : Γ ⊢[PRAAx] congruenceSupport q F N m b B) :
    Γ ⊢[PRAAx] congruenceSupport q F N m (a+b) (jetMul q F R S N A B) := by
  unfold congruenceSupport
  ipra_enter [hj,diff] with [hm,hA,hB] using [subst_congruenceSupport,subst_jetMul]
  refine (jet_mul_at _ _ _ _ _ _ _ _ hj).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [hm,hA,hB,hj,diff] using [subst_congruenceSupport,subst_crossData,rem]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
  exact congruence_pair _ _ _ _ _ _ _ _ _ _ _ _ hm hA hB hj diff (Common.le_of_lt_succ hi)

theorem congruence_support_power (q F R S N m A e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m one A) :
    Γ ⊢[PRAAx] congruenceSupport q F N m e (jetPower q F R S N A e) := by
  ipra_binduct e using [subst_congruenceSupport,subst_jetPower]
  · ipra_rw [jet_power_zero] using [subst_congruenceSupport]
    unfold congruenceSupport
    ipra_enter [hi,diff] using [subst_jetUnit]
    refine (sequence_decode constantBody hi).eqTrans ?_
    ipra_cases (zero_or_succ (var 0)) as [z,s] with [diff]
    · exact .botE _ (diff.impE (congrAp2 remF z (.eqRefl _)))
    · ipra_rw [s,constant_succ] using [subst_inst2]
  · ipra_step [ih] with [hm,hA] using [subst_congruenceSupport,subst_jetPower]
    ipra_rw [jet_power_succ,succ_eq_add_one] using [subst_congruenceSupport]
    exact congruence_support_mul _ _ _ _ _ _ _ _ _ _ hm ih hA

#print axioms congruence_support_at
#print axioms congruence_part_support
#print axioms congruence_support_rescale
#print axioms congruence_support_mul
#print axioms congruence_support_power

end LeanProofs.IPRA.Algebra.FiniteSeries
