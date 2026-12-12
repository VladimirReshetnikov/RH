import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussReverseCycle

/-! A radical direction makes the first difference constant on the
whole box. If that difference is nonzero modulo the conductor, the
original sampled sum cancels, without an estimate on the size of
the radical. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (panel bias realBody reverse_balance)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def response (A : System) (h x : PTm n) :=
  value A.T (inst1 A.q x) (inst1 A.d x) (inst1 A.f x) (inst1 A.r x) h h (inst1 A.z x)

def valueBody (A : System) : PTm 2 := A.argument (var 0) (var 1)
ipra_subst response [subst_value]

theorem value_at (A : System) (i x : PTm n) :
    inst2 A.valueBody i x = A.argument i x := by
  change Syn.subst ![i,x] A.valueBody = _
  simp only [valueBody,subst_argument,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem increment_of_radical (A : System) (h i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hi : Γ ⊢[PRAAx] lt i (A.size x))
    (rad : Γ ⊢[PRAAx] A.radical h x) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] A.argument (vector q (inst1 A.d x) one h i) x ≐
      rem (A.argument i x + A.response h x) q := by
  intro q
  have e : Γ ⊢[PRAAx] A.rate h i x ≐ zero := by
    ipra_elim rad at i with [hi] using [radical,subst_rate,subst_size]
  have p := Common.pos_of_two_le hq
  have u : Γ ⊢[PRAAx] rem (A.offset h i x) q ≐ rem (A.response h x) q :=
    (rem_add_congr p (.eqRefl _) (e.eqTrans (rem_zero q).eqSymm)).eqTrans
      (congrAp2 remF (add_zero _) (.eqRefl _))
  exact (first_difference A.T A.V q _ _ _ _ _ _ hq).eqTrans
    (rem_add_congr p (rem_rem' _ p).eqSymm u)

theorem commute (q d i h : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] vector q d one i h ≐ vector q d one h i := by
  refine SourceCoefficientReductionRadix.eq_of_digits q d _ _ (le_trans Common.one_le_two hq)
    (vector_lt _ _ _ _ _ hq) (vector_lt _ _ _ _ _ hq) ?_
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      Foundations.RuntimePermutationWords.digit (Syn.shift q) (Syn.shift (vector q d one i h)) (var 0) ≐
        Foundations.RuntimePermutationWords.digit (Syn.shift q) (Syn.shift (vector q d one h i)) (var 0)) := by
    ipra_enter [hj] with [hq] using [subst_vector,Foundations.RuntimePermutationWords.subst_digit]
    exact (plus_digit _ _ _ _ _ hq hj).eqTrans ((congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans
      (plus_digit _ _ _ _ _ hq hj).eqSymm)
  exact e.allOpen.wk.impE Prf.hyp0

theorem affine_slope (A : System) (h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (rad : Γ ⊢[PRAAx] A.radical h x) :
    Γ ⊢[PRAAx] slope A.valueBody (inst1 A.q x) (inst1 A.d x) h (A.response h x) x := by
  unfold slope
  ipra_enter [hi] with [hq,rad] using [subst_radical,subst_inst1,subst_response,subst_vector]
  rw [value_at,value_at]
  have p := Common.pos_of_two_le hq
  ipra_rw [commute _ _ _ _ hq] using [subst_argument]
  exact (rem_rem' _ p).eqTrans (A.increment_of_radical _ _ _ hq hi rad)

#print axioms affine_slope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
