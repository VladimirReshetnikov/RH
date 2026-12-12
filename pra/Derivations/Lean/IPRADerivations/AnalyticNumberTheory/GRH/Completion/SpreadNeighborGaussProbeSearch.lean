import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussBlockDensity

/-! Search for the first probe having a prescribed unit response on
the initial columns. The failure score is a sum over the columns.
A single bounded witness, at each selected row, suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Search (mu search_found search_spec)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def mismatch (A : System) (v i j x : PTm n) :=
  let q := inst1 A.q x
  let c := field A.T q (inst1 A.d x) (inst1 A.f x) (inst1 A.r x) v (inst1 A.z x) j
  monus one (eqb (rem c q) (rem (eqb i j) q))

def test (A : System) : PTm 2 :=
  mismatch A (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def score (A : System) : PTm 2 :=
  ap2 (sumF (test A)) (width (inst1 A.f (sndT (var 1)))) (pairT (var 0) (var 1))

def index (A : System) (i x : PTm n) := mu (score A) (A.size x) (pairT i x)
def candidate (A : System) : PTm 2 := index A (var 0) (var 1)

ipra_subst mismatch [subst_field]
ipra_subst index [mu,System.subst_size]

theorem test_at (A : System) (v i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (test A) j (pairT v (pairT i x)) ≐ mismatch A v i j x := by
  ipra_eval [test,subst_mismatch]

theorem score_at (A : System) (v i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (score A) v (pairT i x) ≐
      ap2 (sumF (test A)) (width (inst1 A.f x)) (pairT v (pairT i x)) := by
  ipra_eval [score,subst_width]

theorem candidate_at (A : System) (i x : PTm n) :
    inst2 (candidate A) i x = index A i x := by
  change Syn.subst ![i,x] (candidate A) = _
  simp only [candidate,subst_index,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem found (A : System) (v i x : PTm n)
    (hv : Γ ⊢[PRAAx] lt v (A.size x))
    (hit : Γ ⊢[PRAAx] inst2 (score A) v (pairT i x) ≐ zero) :
    Γ ⊢[PRAAx] lt (index A i x) (A.size x) :=
  (search_found hit hv).andE₁

theorem solved (A : System) (i x : PTm n) (h : Γ ⊢[PRAAx] lt (index A i x) (A.size x)) :
    Γ ⊢[PRAAx] probe A (candidate A) i x := by
  have t := (search_spec (Γ := Γ) (f := score A) (A.size x) zero (pairT i x)).andE₂.andE₁.impE h
  have u := (score_at A (index A i x) i x).eqSymm.eqTrans t
  unfold probe
  ipra_enter [hj] with [u] using [Complement.subst_effect,subst_width,subst_inst1,subst_index]
  have m := sum_zero_elim _ u hj
  have e := (test_at _ _ _ _ _).eqSymm.eqTrans m
  dsimp only [terminalList,Complement.effect]
  rw [candidate_at]
  exact Common.eq_of_eqb_compl_zero e

#print axioms solved

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
