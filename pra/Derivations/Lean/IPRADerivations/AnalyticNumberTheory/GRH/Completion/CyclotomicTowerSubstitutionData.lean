import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicBinomialValue
import IPRADerivations.Core.Division
import IPRADerivations.Core.EvalTactics

/-! Substitution of X^r into a Gaussian polynomial stored in descending
order. The empty list stays empty. A list of degree m retains precisely
its original coefficients at indices 0, r, ..., mr. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open RationalArithmetic (select select_zero select_one subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def span (F r : PTm n) := sg (length F) + pred (length F) * r

def coefficient (F r i : PTm n) := select (sg (rem i r)) (entry F (quo i r)) qzero

def coefficientBody : PTm 2 := coefficient (fstT (var 1)) (sndT (var 1)) (var 0)

def compose (F r : PTm n) := sequence coefficientBody (span F r) (pairT F r)

ipra_subst span [sg,subst_length]
ipra_subst coefficient [sg,subst_entry,subst_qzero,subst_select]
ipra_subst compose [subst_span]

theorem compose_size (F r : PTm n) : Γ ⊢[PRAAx] length (compose F r) ≐ span F r :=
  sequence_length _ _ _

theorem span_empty (F r : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ zero) :
    Γ ⊢[PRAAx] span F r ≐ zero := by
  unfold span
  ipra_rw [hF,sg_zero,pred_zero] using [sg]
  ipra_ring

theorem span_succ (F r m : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m) :
    Γ ⊢[PRAAx] span F r ≐ succ (m*r) := by
  unfold span
  ipra_rw [hF,sg_succ,pred_succ] using [sg]
  ipra_ring

theorem compose_length (F r m : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m) :
    Γ ⊢[PRAAx] length (compose F r) ≐ succ (m*r) :=
  (compose_size F r).eqTrans (span_succ F r m hF)

theorem compose_empty (F r : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ zero) :
    Γ ⊢[PRAAx] length (compose F r) ≐ zero :=
  (compose_size F r).eqTrans (span_empty F r hF)

theorem compose_entry (F r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (span F r)) :
    Γ ⊢[PRAAx] entry (compose F r) i ≐ coefficient F r i := by
  refine (sequence_decode coefficientBody (x := pairT F r) hi).eqTrans ?_
  ipra_eval [inst2,coefficientBody,subst_coefficient]

theorem compose_zero (F r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (span F r))
    (h : Γ ⊢[PRAAx] le one (rem i r)) :
    Γ ⊢[PRAAx] entry (compose F r) i ≐ qzero :=
  (compose_entry F r i hi).eqTrans
    (select_one _ _ _ ((Common.congrSg (Common.pos_of_one_le h)).eqTrans (sg_succ _)))

theorem compose_multiple (F r m k : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] entry (compose F r) (k*r) ≐ entry F k := by
  have ht := lt_congr (.eqRefl _) (span_succ F r m hF).eqSymm
    (Common.lt_succ_of_le (mul_le_mul_right r hk))
  have d := div_mod_unique_at (x := k*r) (q := k) (r := zero)
    (Common.pos_of_one_le hr) (by ipra_ring) hr
  refine (compose_entry F r _ ht).eqTrans
    ((select_zero _ _ _ ((Common.congrSg d.andE₂).eqTrans sg_zero)).eqTrans ?_)
  ipra_rw [d.andE₁] using [subst_entry]

theorem compose_leading (F r m : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] entry (compose F r) zero ≐ entry F zero := by
  have a := compose_multiple F r m zero hF hr (zero_le _)
  ipra_rw [zero_mul] at a using [subst_entry]
  exact a

theorem compose_gap (F r m k j : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt (succ j) r) :
    Γ ⊢[PRAAx] entry (compose F r) (k*r+succ j) ≐ qzero := by
  have ht := lt_congr (.eqRefl _) (span_succ F r m hF).eqSymm
    (Common.lt_succ_of_le (le_of_lt (Order.mul_add_lt_mul hk hj)))
  have d := div_mod_unique_at (x := k*r+succ j) (q := k)
    (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) (by ipra_ring) hj
  exact compose_zero _ _ _ ht (le_congr (.eqRefl _) d.andE₂.eqSymm (Common.one_le_succ _))

#print axioms compose_length
#print axioms compose_empty
#print axioms compose_entry
#print axioms compose_zero
#print axioms compose_multiple
#print axioms compose_leading
#print axioms compose_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
