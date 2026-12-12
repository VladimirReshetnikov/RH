import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitAppend

/-! Every nonzero word occurs. The forced collision in the
extended list must involve its final entry, since evaluation
at the root distinguishes all earlier powers. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H w x u v i j : PTm n}

def index (p d w u : PTm n) := Pigeonhole.phpI list (size p d) (args p d w u)

theorem recover_word (hu : Γ ⊢[PRAAx] member p d u) (hv : Γ ⊢[PRAAx] member p d v)
    (e : Γ ⊢[PRAAx] pred u ≐ pred v) : Γ ⊢[PRAAx] u ≐ v :=
  (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero hu.andE₂)).eqTrans
    ((congrSucc e).eqTrans (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero hv.andE₂)).eqSymm)

private theorem match_last (h : Γ ⊢[PRAAx] realization p d H w x)
    (hu : Γ ⊢[PRAAx] member p d u) (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] le j (size p d))
    (e : Γ ⊢[PRAAx] entry p d w u i ≐ entry p d w u j) :
    Γ ⊢[PRAAx] residue p d w i ≐ u := by
  have hi := lt_of_lt_of_le ij hj
  have a := (earlier w u (Common.ne_of_lt hi)).eqSymm.eqTrans e
  ipra_cases (lt_or_le j (size p d)) as [low,high] with [h,hu,ij,hj,hi,a]
  · have b := recover_word (regular h i) (regular h j) (a.eqTrans (earlier w u (Common.ne_of_lt low)))
    exact .botE _ ((Common.ne_of_lt ij).impE (distinct h hi low b))
  · ipra_rw [le_antisymm hj high,last] at a using [subst_entry]
    exact recover_word (regular h i) hu a

theorem covers (h : Γ ⊢[PRAAx] realization p d H w x) (hu : Γ ⊢[PRAAx] member p d u) :
    Γ ⊢[PRAAx] lt (index p d w u) (size p d) ⋏ residue p d w (index p d w u) ≐ u := by
  ipra_obtain ⟨ij,hj,e⟩ := Pigeonhole.pigeonhole (bounded h hu)
  exact .andI (lt_of_lt_of_le ij hj) (match_last h hu ij hj
    ((list_at _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (list_at _ _ _ _ _))))

#print axioms covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
