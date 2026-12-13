import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceReverse

/-! Read a walk relation on the first unit column as the local vector equation. Only equality of the embedded entries of the two basis columns is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open TerminalLatticeBlocks (ascending slice_same walk_orbit)
open TerminalLatticeSpan (relation fiber subst_fiber)
open TerminalIndexedLattice (walk subst_walk)
open TerminalIndexedMatrix (lift subst_lift mul subst_mul)
open TerminalIndexedCompanion (unit)
open TerminalIndexedColumn (equal subst_equal)
open TerminalCrossScalar (rows subst_rows)
open TerminalLatticeCyclic (basis vectorEquation)
open TerminalLatticeJoint (lift_unit)
open TerminalLatticeKrylov (col col_at subst_col transition reversed orbit subst_orbit orbit_succ)
open TerminalLatticePolynomial (polynomial power power_on polynomial_on)
open SpreadCodedMatrixAlgebra (matId canonicalCells rightMap_id_left rightMap_canonical)
open SpreadMatrixTrace (same row chain flip pre)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_of_equal {A B m j k : PTm n} (h : Γ ⊢[PRAAx] equal A B m j k) :
    Γ ⊢[PRAAx] same (col A m j) (col B m k) m one := by
  unfold same row
  ipra_enter [hi,ht] with [h] using [subst_equal,subst_col]
  exact (col_at _ _ _ _ _ hi ht).eqTrans
    ((TerminalIndexedColumn.get h hi).eqTrans (col_at _ _ _ _ _ hi ht).eqSymm)

theorem at_basis (A B C m k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] relation A B m C) (hk : Γ ⊢[PRAAx] lt k m) :
    let b := col (lift B m) m k
    Γ ⊢[PRAAx] same (rightMap (reversed (lift A m) b m m)
      (col (transition (rows (ascending C m) m) m) m zero) m m one)
      (orbit (lift A m) b m m) m one := by
  intro b
  ipra_specialize h at k as eq with [hk] using [relation,subst_equal,subst_lift,subst_walk,
    subst_mul,subst_fiber,subst_rows]
  exact chain (flip (reverse_sum A B C m k hm hk))
    (chain (flip (column_of_equal eq)) (walk_orbit A B m k m hk))

theorem apply_power (U b m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (rightMap (power U m m) b m m one) (orbit U b m m) m one := by
  have can : Γ ⊢[PRAAx] canonicalCells (orbit U b m m) m one := by
    have aux (j : PTm n) (hj : Γ ⊢[PRAAx] le one j) :
        Γ ⊢[PRAAx] canonicalCells (orbit U b m j) m one := by
      ipra_rw [Common.pos_of_one_le hj,orbit_succ] using [subst_orbit,SpreadCodedMatrixAlgebra.subst_canonicalCells]
      exact rightMap_canonical _ _ _ _ _
    exact aux m hm
  exact chain (power_on _ _ _ _) (rightMap_id_left _ _ _ can)

theorem from_walk (A C m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] relation A (unit m) m C) :
    Γ ⊢[PRAAx] vectorEquation (ascending C m) (lift A m) m := by
  let U := lift A m
  let b := col (lift (unit m) m) m zero
  let B := col (transition (rows (ascending C m) m) m) m zero
  have e := slice_same (lift_unit m) hm
  have q := chain (polynomial_on U b B m m) (at_basis A (unit m) C m zero hm h hm)
  exact chain (flip (polynomial_on U (basis m zero) B m m))
    (chain (pre _ _ (flip e)) (chain q (chain (flip (apply_power U b m hm))
      (chain (pre _ _ e) (apply_power U (basis m zero) m hm)))))

#print axioms column_of_equal
#print axioms at_basis
#print axioms apply_power
#print axioms from_walk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
