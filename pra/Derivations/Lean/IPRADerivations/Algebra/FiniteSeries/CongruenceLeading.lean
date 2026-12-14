import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff
import IPRADerivations.Algebra.FiniteSeries.PowerLeading

/-! # Leading term in a residue class

For a reduced representative a of a residue class, all earlier
rows vanish. The degree-a row of the projection is therefore
preserved under multiplication by any series of constant term one
when the original series is fixed by the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_support_vanish (q F N m a A : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A) :
    Γ ⊢[PRAAx] jetVanish q F N A a := by
  unfold jetVanish
  ipra_enter [hi,early] with [ha,hA] using [subst_congruenceSupport]
  ipra_scope i sh Δ shifting [a]
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) ha)
  have ri := (Division.div_mod_of_lt pos (lt_of_le_of_lt (le_of_lt early) ha)).andE₂
  have ra := (Division.div_mod_of_lt pos ha).andE₂
  refine congruence_support_at _ _ _ _ _ _ _ hA hi (.impI ?_)
  exact lt_irrefl a' _ (lt_congr (ri.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans ra.wk)) (.eqRefl _) early.wk)

theorem congruence_part_mul_leading (q F R S N m a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] lt a m) (hn : Γ ⊢[PRAAx] lt a N)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A)
    (init : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (congruencePart q F N m a A) B) a ≐ entry A a := by
  have low := congruence_support_vanish q F N m a _ ha (congruence_part_support _ _ _ _ _ A)
  have live := lt_congr (zero_add a).eqSymm (.eqRefl _) hn
  refine (entry_congr (jet_mul_comm _ _ _ _ _ _ _ hq hF) (zero_add a).eqSymm).eqTrans ?_
  refine (jet_mul_leading _ _ _ _ _ _ _ _ _ hq (jet_vanish_trivial _ _ _ _) low live).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ init (congruence_part_keep _ _ _ _ _ _ _ hn (.eqRefl _))).eqTrans ?_
  exact (jet_act_at _ _ _ _ _ _ _ _ hn).eqSymm.eqTrans (entry_congr fixed (.eqRefl _))

#print axioms congruence_support_vanish
#print axioms congruence_part_mul_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
