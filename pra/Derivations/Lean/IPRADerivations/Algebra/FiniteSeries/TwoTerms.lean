import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Foundations.SequenceEntries

/-! # Split off two isolated coefficients

Below k only the degrees e and m can contribute. The entries are
needed only when present. Adding zero on the left accounts for
normalization of arbitrary coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem drop_trailing_zero (q F W : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let z := coeffZero q F
    Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F z W) z ≐ coeffAdd q F z W :=
  (add_comm_vec _ _ _ _).eqTrans ((add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans
    (sum_congr _ _ (empty_add_empty _ _) (.eqRefl _)))

theorem jet_two_terms (q F N A e m k u v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (he : Γ ⊢[PRAAx] lt e m) (hm : Γ ⊢[PRAAx] lt m k)
    (first : Γ ⊢[PRAAx] lt e N ⟶ entry A e ≐ u)
    (second : Γ ⊢[PRAAx] lt m N ⟶ entry A m ≐ v)
    (gap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0) (Syn.shift k) ⟶
      neg (Syn.shift e ≐ var 0) ⟶ neg (Syn.shift m ≐ var 0) ⟶
      entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ jetAdd q F N
      (jetAdd q F N (jetMonomial q F N m v) (cutBelow q F N A k)) (jetMonomial q F N e u) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,he,hm,first,second] using
    [subst_jetAdd,subst_jetZero,subst_cutBelow,subst_jetMonomial,subst_entry]
  ipra_scope i sh Δ shifting [q,F,N,A,e,m,k,u,v]
  have off := gap.allOpen.wk.impE hi
  simp only [Syn.shift] at off
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ((sum_congr _ _ (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans ?_)
  refine Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm
  refine Prf.eqTrans ?_ (sum_congr _ _ (jet_add_at _ _ _ _ _ _ hi) (.eqRefl _)).eqSymm
  ipra_cases (lt_or_le i k') as [early,late] with [hi,hq,he,hm,first,second,off]
  · have z := jet_vanish_at _ _ _ _ _ _ (cut_below_vanish q' F' N' A' k') hi early
    ipra_cases (eq_or_ne e' i) as [hit,miss] with [hi,hq,he,first,second,z,off,early]
    · have neq := Order.ne_symm (Common.ne_of_lt (lt_congr hit (.eqRefl _) he))
      have row := (entry_congr (.eqRefl A') hit.eqSymm).eqTrans (first.impE (lt_congr hit.eqSymm (.eqRefl _) hi))
      exact sum_congr _ _ ((sum_congr _ _ (jet_monomial_miss _ _ _ _ _ _ hi neq) z).eqTrans
        (empty_add_empty _ _)).eqSymm (row.eqTrans (jet_monomial_hit _ _ _ _ _ _ hi hit).eqSymm)
    have left := jet_monomial_miss q' F' N' e' u' i hi miss
    refine (drop_trailing_zero _ _ _ hq).eqSymm.eqTrans ?_
    refine sum_congr _ _ ?_ left.eqSymm
    refine (add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ ?_ z.eqSymm)
    ipra_cases (eq_or_ne m' i) as [hit,diff] with [hi,second,off,early,miss]
    · have row := (entry_congr (.eqRefl A') hit.eqSymm).eqTrans (second.impE (lt_congr hit.eqSymm (.eqRefl _) hi))
      exact row.eqTrans (jet_monomial_hit _ _ _ _ _ _ hi hit).eqSymm
    · exact (((off.impE early).impE miss).impE diff).eqTrans (jet_monomial_miss _ _ _ _ _ _ hi diff).eqSymm
  · have mid := lt_of_lt_of_le hm late
    have small := lt_of_lt_of_le he (le_of_lt mid)
    refine (drop_trailing_zero _ _ _ hq).eqSymm.eqTrans ?_
    exact sum_congr _ _ (sum_congr _ _ (jet_monomial_miss _ _ _ _ _ _ hi (Common.ne_of_lt mid)).eqSymm
      (cut_below_keep _ _ _ _ _ _ hi late).eqSymm)
      (jet_monomial_miss _ _ _ _ _ _ hi (Common.ne_of_lt small)).eqSymm

#print axioms jet_two_terms

end LeanProofs.IPRA.Algebra.FiniteSeries
