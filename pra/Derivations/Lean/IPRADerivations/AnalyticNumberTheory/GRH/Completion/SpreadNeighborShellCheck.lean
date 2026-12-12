import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSquareShell

/-! A primitive recursive characteristic test for the integral
square shell. Each summand checks an exact equality. Requiring
the canonical code prevents repetitions from unreduced entries,
arbitrary tails or noncanonical sequence data. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellCheck

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborColumn (canonical subst_canonical integral subst_integral at_index)
open SpreadNeighborScalar (plus minus subst_plus subst_minus)
open SpreadNeighborSquareShell (value subst_value shell subst_shell component)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def miss (a b : PTm n) := monus one (eqb a b)
def integerTest (q : PTm n) := miss (recode q) (signed (plus q) (minus q))
def entryBody : PTm 2 := integerTest (cell (var 1) (var 0) zero)
def rowTest (T V : PTm 2) (j N X x : PTm n) := miss (value T j N X x) (inst2 V j x)
def traceBody (T V : PTm 2) : PTm 2 :=
  rowTest T V (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def cost (T V : PTm 2) (M N X x : PTm n) :=
  miss (canonical X N) X + (ap2 (sumF entryBody) N X +
    ap2 (sumF (traceBody T V)) M (pairT N (pairT X x)))

def test (T V : PTm 2) : PTm 2 :=
  cost T V (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def data (M N x : PTm n) := pairT M (pairT N x)

ipra_subst miss
ipra_subst integerTest [subst_miss,subst_recode,subst_signed,subst_plus,subst_minus]
ipra_subst rowTest [subst_miss,subst_value]
ipra_subst cost [subst_miss,subst_canonical]
ipra_subst data

theorem entry_at (i X : PTm n) :
    inst2 entryBody i X = integerTest (cell X i zero) := by
  simp [inst2,entryBody]

theorem trace_at (T V : PTm 2) (j N X x : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceBody T V) j (pairT N (pairT X x)) ≐ rowTest T V j N X x := by
  ipra_eval [traceBody,subst_rowTest]

theorem test_at (T V : PTm 2) (M N X x : PTm n) :
    Γ ⊢[PRAAx] inst2 (test T V) X (data M N x) ≐ cost T V M N X x := by
  ipra_eval [test,data,subst_cost]

variable {T V : PTm 2} {M N X x a b : PTm n}

theorem matched (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] miss a b ≐ zero :=
  (congrMonus (.eqRefl _) (eqb_of_eq h)).eqTrans (monus_self _)

theorem sound (h : Γ ⊢[PRAAx] inst2 (test T V) X (data M N x) ≐ zero) :
    Γ ⊢[PRAAx] (canonical X N ≐ X) ⋏ shell T V M N X x := by
  have e := (test_at T V M N X x).eqSymm.eqTrans h
  have a := Common.add_eq_zero_right e
  have u := Common.add_eq_zero_left a
  have v := Common.add_eq_zero_right a
  refine .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left e)) (.andI ?_ ?_)
  · ipra_enter [hi] with [u] using [subst_integer,subst_cell]
    have r := sum_zero_elim entryBody u hi
    rw [entry_at] at r
    exact Common.eq_of_eqb_compl_zero r
  · ipra_enter [hj] with [v] using [subst_value]
    exact Common.eq_of_eqb_compl_zero
      ((trace_at _ _ _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ v hj))

theorem complete (e : Γ ⊢[PRAAx] canonical X N ≐ X) (h : Γ ⊢[PRAAx] shell T V M N X x) :
    Γ ⊢[PRAAx] inst2 (test T V) X (data M N x) ≐ zero := by
  refine (test_at _ _ _ _ _ _).eqTrans ((congrAdd (matched e) (congrAdd (b := zero) (d := zero) ?_ ?_)).eqTrans ?_)
  · apply sum_zero_of_bounded
    ipra_enter [hi] with [h] using [subst_shell]
    rw [entry_at]
    exact matched (at_index h.andE₁ hi)
  · apply sum_zero_of_bounded
    ipra_enter [hj] with [h] using [subst_shell]
    exact (trace_at _ _ _ _ _ _).eqTrans (matched (component h hj))
  · ipra_ring

#print axioms sound
#print axioms complete

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellCheck
