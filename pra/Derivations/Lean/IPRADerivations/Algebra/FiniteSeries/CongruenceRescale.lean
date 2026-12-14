import IPRADerivations.Algebra.FiniteSeries.CongruenceTerms
import IPRADerivations.Algebra.FiniteSeries.CongruenceEvaluation
import IPRADerivations.Algebra.FiniteSeries.CongruenceFixed
import IPRADerivations.Algebra.FiniteSeries.EvaluationNormalize

/-! # Recover the sparse rescaling identity at finite precision

A solution g need not be unique. Filter g and split off degrees
one and I+1, without cancelling the tangent of the inner series. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def congruenceTail (q F N I g : PTm n) :=
  cutBelow q F N (congruencePart q F N I one g) (I + succ I)
omit [Coefficients] in
ipra_subst congruenceTail [subst_cutBelow,subst_congruencePart]

theorem congruence_tail_vanish (q F N I g : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N (congruenceTail q F N I g) (I + succ I) :=
  cut_below_vanish _ _ _ _ _

theorem congruence_rescale (q F R S d N I P T g b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le two I)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I one T)
    (row : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ entry g (succ I) ≐ b)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T g) :
    let H := congruenceTail q F (succ d) I g
    Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T
      (jetAdd q F (succ d) (jetAdd q F (succ d) (jetMonomial q F (succ d) (succ I) b) H)
        (jetMonomial q F (succ d) one (entry g one))) := by
  have pos := le_trans Common.one_le_two hi
  refine (congruence_part_rescale _ _ _ _ _ _ _ _ _ supp).eqSymm.eqTrans ?_
  refine (congruence_part_congr _ _ _ _ _ eq).eqTrans ((congruence_part_eval _ _ _ _ _ _ _ _ _ _ pos supp).eqTrans ?_)
  refine (eval_jet_prepend_zero _ _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  exact eval_jet_congr _ _ _ _ _ _ (.eqRefl _)
    (congruence_part_two_terms _ _ _ _ _ _ _ hq hi (.impI (.eqRefl _)) row)

#print axioms congruence_tail_vanish
#print axioms congruence_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
