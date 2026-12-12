import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussProbeSearch

/-! A finite screen on a frequency. It accepts precisely when the
initial polar block admits bounded dual probes. The test has no
externally supplied inverse program. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
variable {n : ℕ} {Γ : List (Fm PTm n)}

def failed (A : System) : PTm 2 := eqb (index A (var 0) (var 1)) (A.size (var 1))

def failures (A : System) (x : PTm n) :=
  ap2 (sumF (failed A)) (width (inst1 A.f x)) x

ipra_subst failures [subst_width]

theorem failed_at (A : System) (i x : PTm n) :
    inst2 (failed A) i x = eqb (index A i x) (A.size x) := by
  change Syn.subst ![i,x] (failed A) = _
  simp only [failed,subst_eqb,subst_index,System.subst_size,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem successful (A : System) (i x : PTm n) (e : Γ ⊢[PRAAx] inst2 (failed A) i x ≐ zero) :
    Γ ⊢[PRAAx] lt (index A i x) (A.size x) := by
  rw [failed_at] at e
  have u : Γ ⊢[PRAAx] le (index A i x) (A.size x) :=
    (Search.search_spec _ zero _).andE₁
  exact .orE (lt_or_eq_of_le u) Prf.hyp0
    (succ_ne_zero' _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans e.wk))

theorem screen (A : System) (x : PTm n) (h : Γ ⊢[PRAAx] failures A x ≐ zero) :
    Γ ⊢[PRAAx] block A (candidate A) x := by
  unfold failures at h
  unfold block
  ipra_enter [hi] with [h] using [subst_probe,System.subst_size,subst_width,subst_inst1]
  have ok := successful _ _ _ (sum_zero_elim _ h hi)
  rw [candidate_at]
  exact .andI ok (solved _ _ _ ok)

theorem witness (A : System) (V : PTm 2) (i x : PTm n)
    (v : Γ ⊢[PRAAx] lt (inst2 V i x) (A.size x)) (h : Γ ⊢[PRAAx] probe A V i x) :
    Γ ⊢[PRAAx] inst2 (failed A) i x ≐ zero := by
  rw [failed_at]
  refine eqb_of_ne (Common.ne_of_lt (found _ _ _ _ v ?_))
  refine (score_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hj] using [subst_width,subst_inst1]
  refine (test_at _ _ _ _ _).eqTrans ?_
  unfold mismatch
  exact (congrMonus (.eqRefl _) (eqb_of_eq (h.allOpen.wk.impE hj))).eqTrans (monus_self _)

theorem accepted (A : System) (V : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] block A V x) :
    Γ ⊢[PRAAx] failures A x ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hi] using [subst_width,subst_inst1]
  have a := h.allOpen.wk.impE hi
  exact witness _ _ _ _ a.andE₁ a.andE₂

#print axioms screen

#print axioms accepted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
