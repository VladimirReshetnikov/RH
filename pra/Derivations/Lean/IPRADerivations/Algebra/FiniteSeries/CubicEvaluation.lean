import IPRADerivations.Algebra.FiniteSeries.CubicSubstitution
import IPRADerivations.Algebra.FiniteSeries.CubicPrefix
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Foundations.SequenceTruncation

/-! # A coordinate on the cubic as a polynomial of the other coordinate

The fixed point and the zero polynomial agree in degree zero.
Each iteration improves agreement by one. The construction works
through the chosen degree without ever dividing by the tangent. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at
  prefixThrough subst_prefixThrough prefix_through_eq same_through_of_prefix_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_cubic_prefix (q F R S d T X a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T)
    (hx : Γ ⊢[PRAAx] jetVanish q F (succ d) X one)
    (eq : Γ ⊢[PRAAx] X ≐ cubicStep q F R S (succ d) a T X)
    (bound : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] sameThrough X (evalJet q F R S d (succ d) T (cubicIteration q F R S d a j)) j := by
  apply same_through_of_prefix_eq
  ipra_induct_upto j using [subst_prefixThrough,subst_evalJet,subst_cubicIteration]
  · apply prefix_through_eq
    ipra_rw [cubic_iteration_zero,eval_jet_zero _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)]
      using [subst_sameThrough,subst_evalJet]
    unfold sameThrough
    ipra_enter [hi] with [hx] using [subst_jetVanish,subst_jetZero]
    have live := Common.lt_succ_of_le (le_trans hi (zero_le (Syn.shift d)))
    exact (jet_vanish_at _ _ _ _ _ _ hx live (Common.lt_succ_of_le hi)).eqTrans (jet_zero_at _ _ _ _ live).eqSymm
  · ipra_step [ih,ltj] with [hq,hF,hR,hd,low,fix,hx,eq,bound] using
      [subst_prefixThrough,subst_evalJet,subst_cubicIteration,subst_jetVanish,subst_jetAct,subst_coeffUnit,subst_cubicStep,pw]
    ipra_scope i sh Δ shifting [q,F,R,S,d,T,X,a]
    have live := Common.lt_succ_of_le (lt_of_lt_of_le ltj bound)
    let v := cubicIteration q' F' R' S' d' a' i
    let B := evalJet q' F' R' S' d' (succ d') T' v
    have step := cubic_step_prefix q' F' R' S' (succ d') a' T' X' B i low hx (same_through_of_prefix_eq ih) live
    have row := eval_cubic_succ q' F' R' S' d' T' a' i hq hF hR hd low fix
    apply prefix_through_eq
    ipra_rw [eq,row] using [subst_sameThrough]
    exact step

theorem eval_cubic (q F R S d T X a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) T ≐ T)
    (hx : Γ ⊢[PRAAx] jetVanish q F (succ d) X one)
    (eq : Γ ⊢[PRAAx] X ≐ cubicStep q F R S (succ d) a T X) :
    Γ ⊢[PRAAx] X ≐ evalJet q F R S d (succ d) T (cubicIteration q F R S d a d) := by
  have rows := eval_cubic_prefix _ _ _ _ _ _ _ _ _ hq hF hR hd low fix hx eq (le_refl _)
  ipra_rw [eq] at rows using [subst_sameThrough]
  refine eq.eqTrans (sequence_eq_of_entries _ _ _ _ _ ?_)
  ipra_enter [hi] with [rows] using [subst_sameThrough,subst_cubicStep,subst_evalJet,subst_cubicIteration]
  exact same_through_at rows (Common.le_of_lt_succ hi)

#print axioms eval_cubic_prefix
#print axioms eval_cubic

end LeanProofs.IPRA.Algebra.FiniteSeries
