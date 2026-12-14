import IPRADerivations.Algebra.FiniteSeries.CongruenceLeading
import IPRADerivations.Algebra.FiniteSeries.EvaluationClassZero
import IPRADerivations.Foundations.SequenceEntries

/-! # The first positive row of the zero residue class

Changing the class representative preserves both support and the
projected table. A class-zero series with zero constant coefficient
has order at least the period, even outside the truncation range. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalArithmetic (subst_select)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_support_residue (q F N I a b A : PTm n)
    (eq : Γ ⊢[PRAAx] rem a I ≐ rem b I) (supp : Γ ⊢[PRAAx] congruenceSupport q F N I a A) :
    Γ ⊢[PRAAx] congruenceSupport q F N I b A := by
  unfold congruenceSupport
  ipra_enter [hi,miss] with [eq,supp] using [rem,subst_congruenceSupport]
  exact congruence_support_at _ _ _ _ _ _ _ supp hi
    (.impI (miss.wk.impE (Prf.hyp0.eqTrans eq.wk)))

theorem congruence_part_residue (q F N I a b A : PTm n)
    (eq : Γ ⊢[PRAAx] rem a I ≐ rem b I) :
    Γ ⊢[PRAAx] congruencePart q F N I a A ≐ congruencePart q F N I b A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [eq] using [rem,subst_congruencePart]
  refine (congruence_part_at _ _ _ _ _ _ _ hi).eqTrans
    (Prf.eqTrans ?_ (congruence_part_at _ _ _ _ _ _ _ hi).eqSymm)
  ipra_rw [eq] using [subst_select,subst_eqb]

theorem congruence_zero_vanish (q F N I A : PTm n)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I zero A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetVanish q F N A I := by
  unfold jetVanish
  ipra_enter [hi,gap] with [supp,init] using [subst_congruenceSupport,subst_entry]
  ipra_cases (lt_or_le (var 0) one) as [first,later] with [hi,gap,supp,init]
  · exact (entry_congr (.eqRefl _) (le_antisymm (Common.le_of_lt_succ first) (zero_le _))).eqTrans init
  exact congruence_support_zero_gap _ _ _ _ _ _ supp later gap hi

omit [Coefficients] in
theorem period_rem_zero (I : PTm n) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] rem I I ≐ rem zero I :=
  (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul (k := one) (Common.pos_of_one_le hI)).andE₂

theorem congruence_part_mul_period (q F R S N I A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I N)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (congruencePart q F N I zero A) B) I ≐ entry A I := by
  have init := (congruence_part_keep q F N I zero A zero
    (lt_of_le_of_lt (zero_le _) live) (.eqRefl _)).eqTrans hA
  have low := congruence_zero_vanish _ _ _ _ _ (congruence_part_support _ _ _ _ _ _) init
  refine (entry_congr (jet_mul_comm _ _ _ _ _ _ _ hq hF) (zero_add I).eqSymm).eqTrans ?_
  refine (jet_mul_leading _ _ _ _ _ _ _ _ _ hq (jet_vanish_trivial _ _ _ _) low
    (lt_congr (zero_add I).eqSymm (.eqRefl _) live)).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ hB (congruence_part_keep _ _ _ _ _ _ _ live
    (period_rem_zero I hI))).eqTrans ?_
  exact (jet_act_at _ _ _ _ _ _ _ _ live).eqSymm.eqTrans (entry_congr fixed (.eqRefl _))

#print axioms congruence_support_residue
#print axioms congruence_part_residue
#print axioms congruence_zero_vanish
#print axioms period_rem_zero
#print axioms congruence_part_mul_period

end LeanProofs.IPRA.Algebra.FiniteSeries
