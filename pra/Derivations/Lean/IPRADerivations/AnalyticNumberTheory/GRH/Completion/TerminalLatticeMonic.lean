import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeTransport

/-! The m-th power relation on the starting columns implies the
companion identity in every fiber. Thus the minimizing basis carries
X integrally, without a cyclicity assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedColumn (equal compose_at subst_equal)
open TerminalIndexedCompanion (companion next_column last_column identity integral_companion subst_companion)
open TerminalIndexedLattice (walk advance subst_walk)
open TerminalIndexedMatrix (lift same sameRow mul get symm lift_product subst_lift subst_mul subst_same)
open TerminalLatticeMap (carries)
open TerminalLocalCoefficient (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relation (X B m C : PTm n) :=
  let D := lift (walk (Syn.shift X) (Syn.shift B) (Syn.shift m) (Syn.shift m)) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ equal D
    (mul (lift (fiber (Syn.shift X) (Syn.shift B) (Syn.shift m) (var 0)) (Syn.shift m))
      (lift (rows (Syn.shift C) (Syn.shift m)) (Syn.shift m)) (Syn.shift m)) (Syn.shift m) (var 0) zero)

ipra_subst relation [subst_equal,subst_mul,subst_lift,subst_fiber,subst_walk,subst_rows,
  Syn.subst_shift,Syn.shift_subst]

theorem next (X B m j : PTm n) :
    Γ ⊢[PRAAx] same (mul (lift X m) (lift (walk X B m j) m) m) (lift (walk X B m (succ j)) m) m := by
  ipra_rw [advance X B m j] using [subst_same,subst_lift]
  exact symm (lift_product _ _ _)

private theorem shifted (X B m C k i j : PTm n) (h : Γ ⊢[PRAAx] relation X B m C)
    (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (lift (walk X B m (succ j)) m) i k ≐
      cell (mul (lift (fiber X B m k) m) (lift (companion C m) m) m) i j := by
  ipra_cases (lt_or_le (succ j) m) as [inside,last] with [h,hk,hi,hj]
  · have a := compose_at (lift (fiber X B m k) m) (next_column C m j hj inside) hi hj inside
    have b := identity (fiber X B m k) m i (succ j) hi inside
    exact ((a.eqTrans b).eqTrans (TerminalIndexedColumn.get (fiber_column X B m k _ hk inside) hi)).eqSymm
  · have e := le_antisymm hj last
    have hm := le_trans (Common.one_le_succ i) hi
    have a := compose_at (lift (fiber X B m k) m) (last_column C m j hj e) hi hj hm
    ipra_specialize h at k as v with [hk] using [relation,subst_equal,subst_mul,subst_lift,subst_fiber,subst_walk,subst_rows]
    have w := TerminalIndexedColumn.get v hi
    ipra_rw [e] using [subst_cell,subst_lift,subst_walk]
    exact w.eqTrans a.eqSymm

private theorem fiber_action (X B m C k : PTm n)
    (h : Γ ⊢[PRAAx] relation X B m C) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] same (mul (lift X m) (lift (fiber X B m k) m) m)
      (mul (lift (fiber X B m k) m) (lift (companion C m) m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h,hk] using [subst_relation,subst_fiber,subst_lift,subst_mul,subst_companion]
  ipra_scope [i,j] sh Δ shifting [X,B,m,C,k]
  have a := compose_at (lift X' m') (fiber_column X' B' m' k' j hk hj) hi hj hk
  have b := get (next X' B' m' j) hi hk
  exact a.eqTrans (b.eqTrans (shifted X' B' m' C' k' i j h hk hi hj))

theorem fibers (X B m C : PTm n) (h : Γ ⊢[PRAAx] relation X B m C) :
    Γ ⊢[PRAAx] preserved true X B m (lift X m) (companion C m) := by
  unfold preserved
  ipra_enter [hk] with [h] using [subst_relation,subst_block,subst_lift,subst_mul,subst_companion]
  exact fiber_action _ _ _ _ _ h hk

def representation (p X B m C : PTm n) :=
  collect true X B m (index p X B m) (companion C m)

ipra_subst representation [subst_collect,subst_index,subst_companion]

theorem extend (p X B m C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hc : Γ ⊢[PRAAx] coefficients p C m) (h : Γ ⊢[PRAAx] relation X B m C) :
    Γ ⊢[PRAAx] carries p (lift X m) (basis p X B m) (basis p X B m)
      (representation p X B m C) m :=
  transport true p X B m (lift X m) (companion C m) hp hn
    (integral_companion p C m hp hc) (fibers X B m C h)

#print axioms fibers
#print axioms extend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
