import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointTargets

/-! Follow a rational matrix walk through a rectangular
intertwiner. Both the identity matrix and the recurrence are
read from the existing rational program. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeMixed (orbit subst_orbit)
open TerminalIndexedLattice (walk subst_walk start)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticePolynomial (power subst_power power_zero power_succ mapped subst_mapped identity compose)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalFiberVandermonde (delta_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_unit (m : PTm n) :
    Γ ⊢[PRAAx] same (lift (unit m) m) (matId m) m m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_lift,subst_unit,subst_matId]
  exact (TerminalIndexedColumn.get (TerminalIndexedCompanion.unit_column _ _ hj) hi).eqTrans
    ((TerminalIndexedScale.entry _ _ _ _ hi hj).eqTrans
      ((qmul_one_right _ (delta_canonical _ _)).eqTrans (matId_at _ _ _ hi hj).eqSymm))

theorem walk_map (C X V r m j : PTm n) (h : Γ ⊢[PRAAx] mapped C (lift X m) V r m) :
    Γ ⊢[PRAAx] mapped C (lift (orbit X m j) m) (power V r j) r m := by
  unfold orbit
  ipra_binduct_upto j using [subst_mapped,subst_walk,subst_lift,subst_power]
  · ipra_rw [start,power_zero] using [subst_mapped,subst_lift]
    exact chain (pre _ _ (lift_unit _)) (identity _ _ _)
  · ipra_step [ih,_hj] with [h] using [subst_mapped,subst_walk,subst_lift,subst_unit,subst_power]
    ipra_rw [power_succ] using [subst_mapped]
    exact compose (flip (TerminalLatticeSpan.next _ _ _ _)) h ih

#print axioms lift_unit
#print axioms walk_map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
