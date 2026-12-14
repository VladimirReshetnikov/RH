import IPRADerivations.Algebra.FiniteSeries.Monomial
import IPRADerivations.Algebra.FiniteSeries.Extend

/-! # Evaluating a list of monomials in a truncated coefficient table

Each occurrence has an address and a coefficient. Repeated addresses
are retained, so distinct occurrences contribute independently.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def occurrenceData (q F N x : PTm n) := jetSumData q F N x
omit [Coefficients] in
ipra_subst occurrenceData [subst_jetSumData]

def occurrenceBody (a c : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let n := sndT (var 1)
  jetMonomial (fstT p) (sndT p) (fstT n) (inst2 a (var 0) (sndT n)) (inst2 c (var 0) (sndT n))

theorem occurrence_at (a c : PTm 2) (q F N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (occurrenceBody a c) i (occurrenceData q F N x) ≐
      jetMonomial q F N (inst2 a i x) (inst2 c i x) := by
  ipra_eval [occurrenceBody,occurrenceData,jetSumData,subst_jetMonomial,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT q F) (pairT N x)
  exact jet_monomial_congr _ _ _ (congrInst2 _ (.eqRefl i) data.sndE)
    (congrInst2 _ (.eqRefl i) data.sndE)

/-- Evaluate all m occurrences. The address and coefficient programs
share the same parameter x. -/
def evalOccurrences (a c : PTm 2) (q F N m x : PTm n) :=
  jetSum (occurrenceBody a c) q F N m (occurrenceData q F N x)
omit [Coefficients] in
ipra_subst evalOccurrences [subst_jetSum,subst_occurrenceData]

theorem eval_occurrences_zero (a c : PTm 2) (q F N x : PTm n) :
    Γ ⊢[PRAAx] evalOccurrences a c q F N zero x ≐ jetZero q F N :=
  jet_sum_zero _ _ _ _ _

theorem eval_occurrences_succ (a c : PTm 2) (q F N m x : PTm n) :
    Γ ⊢[PRAAx] evalOccurrences a c q F N (succ m) x ≐ jetAdd q F N
      (evalOccurrences a c q F N m x) (jetMonomial q F N (inst2 a m x) (inst2 c m x)) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans (jet_add_congr _ _ _ (.eqRefl _) (occurrence_at _ _ _ _ _ _ _))

theorem eval_occurrences_congr (a c b d : PTm 2) (q F N m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      (inst2 a (var 0) (Syn.shift x) ≐ inst2 b (var 0) (Syn.shift y)) ⋏
      (inst2 c (var 0) (Syn.shift x) ≐ inst2 d (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] evalOccurrences a c q F N m x ≐ evalOccurrences b d q F N m y := by
  unfold evalOccurrences
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_occurrenceData]
  have e := h.allOpen.wk.impE hi
  exact (occurrence_at _ _ _ _ _ _ _).eqTrans ((jet_monomial_congr _ _ _ e.andE₁ e.andE₂).eqTrans
    (occurrence_at _ _ _ _ _ _ _).eqSymm)

/-- Read a coefficient by summing any program which filters occurrences
by address. A matching occurrence contributes exactly its coefficient. -/
theorem eval_occurrences_at (a c f : PTm 2) (q F N m x t y : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      select (eqb (inst2 a (var 0) (Syn.shift x)) (Syn.shift t))
        (coeffZero (Syn.shift q) (Syn.shift F)) (inst2 c (var 0) (Syn.shift x)) ≐
      inst2 f (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] entry (evalOccurrences a c q F N m x) t ≐ coeffSum f q F m y := by
  unfold evalOccurrences
  refine (jet_sum_at _ _ _ _ _ _ _ ht).eqTrans (fold_congr _ _ _ _ _ _ _ ?_)
  ipra_enter [hi] with [ht] using [subst_occurrenceData]
  refine (jet_slice_at _ _ _ _).eqTrans ((entry_congr (occurrence_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  exact (jet_monomial_at _ _ _ _ _ _ ht).eqTrans (h.allOpen.wk.impE hi)

#print axioms occurrence_at
#print axioms eval_occurrences_zero
#print axioms eval_occurrences_succ
#print axioms eval_occurrences_congr
#print axioms eval_occurrences_at

end LeanProofs.IPRA.Algebra.FiniteSeries
