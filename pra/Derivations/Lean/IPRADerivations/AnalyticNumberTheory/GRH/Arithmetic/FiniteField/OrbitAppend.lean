import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitRegular

/-! Append a requested nonzero word to the first p^d−1 powers.
Index all entries by their predecessors to use the bounded
pigeonhole principle with precisely p^d−1 possible values. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (p d w u i : PTm n) :=
  let b := eqb i (size p d)
  pred (b*u + monus one b * residue p d w i)

ipra_subst entry [subst_size,subst_residue]

def list : PTm 2 :=
  let z := var 1
  entry (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (var 0)

theorem list_at (p d w u i : PTm n) :
    Γ ⊢[PRAAx] inst2 list i (args p d w u) ≐ entry p d w u i := by
  unfold args
  ipra_eval [list,subst_entry]

variable {p d H w x u i : PTm n}

theorem last (p d w u : PTm n) :
    Γ ⊢[PRAAx] entry p d w u (size p d) ≐ pred u := by
  dsimp only [entry]
  ipra_rw [eqb_of_eq (.eqRefl (size p d)),one_mul,monus_self,zero_mul,add_zero]

theorem earlier (w u : PTm n) (e : Γ ⊢[PRAAx] neg (i ≐ size p d)) :
    Γ ⊢[PRAAx] entry p d w u i ≐ pred (residue p d w i) := by
  dsimp only [entry]
  ipra_rw [eqb_of_ne e,zero_mul,zero_add,monus_zero,one_mul]

theorem index_lt (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] member p d u) :
    Γ ⊢[PRAAx] lt (pred u) (size p d) := by
  have e := Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero hu.andE₂)
  ipra_le! with [e,hu.andE₁,cardinality h]

theorem bounded (h : Γ ⊢[PRAAx] realization p d H w x) (hu : Γ ⊢[PRAAx] member p d u) :
    Γ ⊢[PRAAx] Permutation.rangeAll list (size p d) (args p d w u) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [h,hu] using [subst_realization,subst_member,subst_args,subst_size]
  ipra_rw [list_at]
  ipra_cases (eq_or_ne (var 0) (size (Syn.shift p) (Syn.shift d))) as [e,ne] with [h,hu]
  · ipra_rw [e,last] using [subst_entry]
    exact index_lt h.andE₁ hu
  · ipra_rw [earlier _ _ ne]
    exact index_lt h.andE₁ (regular h _)

#print axioms list_at
#print axioms bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
