import IPRADerivations.Algebra.FiniteSeries.InverseIteration
import IPRADerivations.Algebra.FiniteSeries.SubstitutionPrefix
import IPRADerivations.Algebra.FiniteSeries.EvaluationComposition
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Foundations.SequenceTruncation

/-! # Recover a change of coordinate at the given precision

Starting with the zero series, substitute T into the formal iteration
X + E(V). If Y = T + E(Y) and E has order at least two, the result
agrees with Y through one more degree after each iteration. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at
  prefixThrough subst_prefixThrough prefix_through_eq same_through_of_prefix_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_inverse_succ (q F R S d T E i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T) :
    let ev := evalJet q F R S d (succ d)
    Γ ⊢[PRAAx] ev T (inverseIteration q F R S d E (succ i)) ≐
      jetAdd q F (succ d) T (ev (ev T (inverseIteration q F R S d E i)) E) := by
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (inverse_iteration_succ _ _ _ _ _ _ _)).eqTrans ?_
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  exact jet_add_congr _ _ _ ((eval_jet_linear_term _ _ _ _ _ _ _ _ hq hF hR hd
    (unit_square _ _ _ _ hq hF hR)).eqTrans fix) (eval_jet_comp_same _ _ _ _ _ _ _ _ hq hF hR low)

theorem eval_inverse_prefix (q F R S d T Y E j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T)
    (hy : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q F (succ d) T (evalJet q F R S d (succ d) Y E))
    (bound : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] sameThrough Y (evalJet q F R S d (succ d) T (inverseIteration q F R S d E j)) j := by
  apply same_through_of_prefix_eq
  ipra_induct_upto j using [subst_prefixThrough,subst_evalJet,subst_inverseIteration]
  · apply prefix_through_eq
    ipra_rw [inverse_iteration_zero,eval_jet_zero _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)]
      using [subst_sameThrough,subst_evalJet]
    unfold sameThrough
    ipra_enter [hi] with [hy] using [subst_jetVanish,subst_jetZero]
    have live := Common.lt_succ_of_le (le_trans hi (zero_le (Syn.shift d)))
    exact (jet_vanish_at _ _ _ _ _ _ hy live (Common.lt_succ_of_le hi)).eqTrans (jet_zero_at _ _ _ _ live).eqSymm
  · ipra_step [ih,ltj] with [hq,hF,hR,hd,low,fix,hy,he,eq,bound] using
      [subst_prefixThrough,subst_evalJet,subst_inverseIteration,subst_jetVanish,subst_jetAct,subst_coeffUnit,subst_jetAdd,pw]
    ipra_scope i sh Δ shifting [q,F,R,S,d,T,Y,E]
    have live := Common.lt_succ_of_le (lt_of_lt_of_le ltj bound)
    let v := inverseIteration q' F' R' S' d' E' i
    let B := evalJet q' F' R' S' d' (succ d') T' v
    have step := eval_jet_next_prefix q' F' R' S' d' (succ d') Y' B E' i hy he live
      (same_through_of_prefix_eq ih)
    have row := eval_inverse_succ q' F' R' S' d' T' E' i hq hF hR hd low fix
    apply prefix_through_eq
    ipra_rw [eq,row] using [subst_sameThrough]
    exact jet_add_same_through _ _ _ _ _ _ _ live step

theorem eval_inverse (q F R S d T Y E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T)
    (hy : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q F (succ d) T (evalJet q F R S d (succ d) Y E)) :
    Γ ⊢[PRAAx] Y ≐ evalJet q F R S d (succ d) T (inverseIteration q F R S d E d) := by
  have rows := eval_inverse_prefix _ _ _ _ _ _ _ _ _ hq hF hR hd low fix hy he eq (le_refl _)
  ipra_rw [eq] at rows using [subst_sameThrough]
  refine eq.eqTrans (sequence_eq_of_entries _ _ _ _ _ ?_)
  ipra_enter [hi] with [rows] using [subst_sameThrough,subst_jetAdd,subst_evalJet,subst_inverseIteration]
  exact same_through_at rows (Common.le_of_lt_succ hi)

#print axioms eval_inverse_succ
#print axioms eval_inverse_prefix
#print axioms eval_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
