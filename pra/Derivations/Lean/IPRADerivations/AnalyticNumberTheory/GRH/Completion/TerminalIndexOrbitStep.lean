import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitCoordinates

/-! When G has the same companion recursion on D and B, the
coordinates of the next column of D are obtained by one rational
companion step on the preceding coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open TerminalIndexedColumn (equal compose_at subst_equal)
open TerminalIndexedCompanion (companion subst_companion next_column identity)
open TerminalIndexedLattice (walk advance subst_walk)
open TerminalIndexedMatrix (lift mul same get trans symm assoc compose refl lift_product subst_lift subst_mul subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shifts (G C D m : PTm n) :=
  same (mul G (lift D m) m) (mul (lift D m) (lift (companion C m) m) m) m

def state (C B D U m j : PTm n) :=
  equal (lift D m) (mul (lift B m) (lift (walk (companion C m) U m j) m) m) m j zero

ipra_subst shifts [subst_same,subst_mul,subst_lift,subst_companion]
ipra_subst state [subst_equal,subst_lift,subst_mul,subst_walk,subst_companion]

theorem shift_entry (G C D m i j : PTm n) (d : Γ ⊢[PRAAx] shifts G C D m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hn : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] cell (mul G (lift D m) m) i j ≐ cell (lift D m) i (succ j) :=
  (get d hi hj).eqTrans ((compose_at (lift D m) (next_column C m j hj hn) hi hj hn).eqTrans
    (identity D m i (succ j) hi hn))

private theorem walk_step (G C B U m j : PTm n) (b : Γ ⊢[PRAAx] shifts G C B m) :
    Γ ⊢[PRAAx] same (mul G (mul (lift B m) (lift (walk (companion C m) U m j) m) m) m)
      (mul (lift B m) (lift (walk (companion C m) U m (succ j)) m) m) m := by
  let H := companion C m
  let W := walk H U m j
  ipra_rw [advance (companion C m) U m j] using [subst_same,subst_mul,subst_lift]
  have a := trans (symm (assoc G (lift B m) (lift W m) m)) (compose b (refl (lift W m) m))
  have z := trans (Γ := Γ) (assoc (lift B m) (lift H m) (lift W m) m)
    (compose (refl (lift B m) m) (symm (lift_product H W m)))
  exact trans a z

theorem step (G C B D U m j : PTm n)
    (b : Γ ⊢[PRAAx] shifts G C B m) (d : Γ ⊢[PRAAx] shifts G C D m)
    (hj : Γ ⊢[PRAAx] lt j m) (hn : Γ ⊢[PRAAx] lt (succ j) m)
    (ih : Γ ⊢[PRAAx] state C B D U m j) :
    Γ ⊢[PRAAx] state C B D U m (succ j) := by
  have e := walk_step G C B U m j b
  unfold state equal
  ipra_enter [hi] with [d,hj,hn,ih,e] using [subst_shifts,subst_state,subst_same,subst_mul,subst_lift,
    subst_walk,subst_companion]
  ipra_scope i sh Δ shifting [G]
  have hm := le_trans (Common.one_le_succ i) hi
  exact (shift_entry _ _ _ _ _ _ d hi hj hn).eqSymm.eqTrans
    ((compose_at G' ih hi hj hm).eqTrans (get e hi hm))

#print axioms shift_entry
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
