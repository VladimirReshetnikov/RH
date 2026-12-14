import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport
import IPRADerivations.Algebra.FiniteSeries.CongruenceSum
import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Foundations.SequenceEntries

/-! # Selecting a residue class commutes with substitution

When T is supported in class one, the term of degree j in the
outer series contributes only to powers congruent to j. No tangent
coefficient has to be cancelled. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_act (q F R S N m a A j B u : PTm n)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N m j A) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] congruencePart q F N m a (jetAct q F R S N (entry B j) A) ≐
      jetAct q F R S N (entry (congruencePart q F u m a B) j) A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [supp,hj] using
    [subst_congruencePart,subst_congruenceSupport,subst_jetAct,subst_entry]
  ipra_scope i sh Δ shifting [q,F,R,S,N,m,a,A,j,B,u]
  refine Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm
  ipra_cases (eq_or_ne (rem i m') (rem j' m')) as [same,diff] with [hi,hj,supp]
  · ipra_cases (eq_or_ne (rem j' m') (rem a' m')) as [hit,miss] with [hi,hj,same]
    · refine (congruence_part_keep _ _ _ _ _ _ _ hi (same.eqTrans hit)).eqTrans
        ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_)
      exact mul_pair_congr _ _ _ _ (congruence_part_keep _ _ _ _ _ _ _ hj hit).eqSymm (.eqRefl _)
    · have off : _ ⊢[PRAAx] neg (rem i m' ≐ rem a' m') :=
        .impI (miss.wk.impE (same.wk.eqSymm.eqTrans .hyp0))
      refine (congruence_part_drop _ _ _ _ _ _ _ hi off).eqTrans ?_
      exact ((mul_pair_congr _ _ _ _ (congruence_part_drop _ _ _ _ _ _ _ hj miss) (.eqRefl _)).eqTrans
        (empty_left_product _ _ _ _ _)).eqSymm
  · have z := congruence_support_at _ _ _ _ _ _ _ supp hi diff
    refine Prf.eqTrans ?_ ((mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)).eqSymm
    ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [hit,miss] with [hi,z]
    · refine (congruence_part_keep _ _ _ _ _ _ _ hi hit).eqTrans ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_)
      exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)
    · exact congruence_part_drop _ _ _ _ _ _ _ hi miss

theorem congruence_part_eval (q F R S d N m a T g : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N m one T) :
    Γ ⊢[PRAAx] congruencePart q F N m a (evalJet q F R S d N T g) ≐
      evalJet q F R S d N T (congruencePart q F (succ d) m a g) := by
  apply congruence_part_sum (taylorBody jetEntry) (taylorBody jetEntry) q F N m a (succ d)
    (taylorData q F R S N T g) (taylorData q F R S N T (congruencePart q F (succ d) m a g))
  ipra_enter [hj] with [hm,supp] using [subst_taylorData,subst_congruenceSupport,subst_congruencePart]
  ipra_scope j sh Δ shifting [q,F,R,S,N,m,a,T,g,d]
  have power := congruence_support_power q' F' R' S' N' m' T' j hm supp
  refine (congruence_part_congr _ _ _ _ _ ((taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans
    (jet_act_congr _ _ _ _ _ (jet_entry _ _) (.eqRefl _)))).eqTrans ?_
  refine (congruence_part_act _ _ _ _ _ _ _ _ _ g' _ power hj).eqTrans ?_
  exact ((taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans
    (jet_act_congr _ _ _ _ _ (jet_entry _ _) (.eqRefl _))).eqSymm

#print axioms congruence_part_act
#print axioms congruence_part_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
