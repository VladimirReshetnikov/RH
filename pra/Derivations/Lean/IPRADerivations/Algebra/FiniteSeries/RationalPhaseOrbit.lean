import IPRADerivations.Algebra.FiniteAlgebra.CyclicAction
import IPRADerivations.Algebra.FiniteSeries.RationalTraceSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCyclicShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # A full cycle of phases has trace zero

For each output coordinate, translate the phase index to get the
same scalar sum as at coordinate zero. The resulting constant vector
represents a multiple of 1 + X + ⋯ + X^s. Its normalized trace vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_left subtract_congr subtract_self)
open RationalSumConstants (sum_constant)
open RationalFiniteFubini (column)
open GaussianRationalFubini (column_entry columnBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_trace_constant (Y s z : PTm n) (wf : Γ ⊢[PRAAx] wellFormed z)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift s)) ⟶
      entry (Syn.shift Y) (var 0) ≐ Syn.shift z)) :
    Γ ⊢[PRAAx] rationalTrace Y s ≐ scalarZero := by
  have head : Γ ⊢[PRAAx] entry Y zero ≐ z := by
    have hz : Γ ⊢[PRAAx] lt zero (succ s) := Common.one_le_succ s
    ipra_elim h at zero with [hz] using [subst_entry]
  have total : Γ ⊢[PRAAx] rationalAtOne Y (succ s) ≐
      RationalArithmetic.multiply z (GaussianRationalSyntheticBounds.natCode (succ s)) := by
    refine Prf.eqTrans ?_ (sum_constant _ _ wf)
    refine RationalKernel.sum_eq _ _ _ _ _ ?_
    ipra_enter [hi]
    simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact h.allOpen.wk.impE hi
  exact (multiply_congr ((subtract_congr (multiply_congr head (.eqRefl _)) total).eqTrans
    (subtract_self _)) (.eqRefl _)).eqTrans (multiply_zero_left _)

def phaseOrbit : PTm 2 := phaseVector (fstT (var 1)) (var 0) (sndT (var 1))

theorem phase_orbit_at (m Z k : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseOrbit k (pairT m Z) ≐ phaseVector m k Z := by
  ipra_eval [phaseOrbit,subst_phaseVector]

private theorem orbit_cell (m Z i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (traceMatrix phaseOrbit)) k (pairT i (pairT m Z)) ≐
      entry (phaseVector m k Z) i :=
  (column_entry _ _ _ _).eqTrans ((trace_matrix_at _ _ _ _).eqTrans
    (entry_congr (phase_orbit_at _ _ _) (.eqRefl _)))

theorem phase_orbit_constant (m Z i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coordinateSum phaseOrbit m m (pairT m Z)) i ≐
      column (traceMatrix phaseOrbit) zero m (pairT m Z) := by
  refine (coordinate_sum_at _ _ _ _ _ hi).eqTrans
    (RationalCyclicShift.sum_eq_of_shift _ _ m i _ _ (le_trans (Common.one_le_succ i) hi) (le_of_lt hi) ?_)
  ipra_enter [hk] with [hi] using [subst_pairT,subst_inst2,rem,subst_ap2]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  exact (orbit_cell _ _ _ _).eqTrans
    ((phase_translate_zero _ _ _ _ hi hk).eqTrans (orbit_cell _ _ _ _).eqSymm)

theorem phase_orbit_trace (s Z : PTm n) :
    Γ ⊢[PRAAx] rationalTrace (coordinateSum phaseOrbit (succ s) (succ s) (pairT (succ s) Z)) s ≐
      scalarZero := by
  refine rational_trace_constant _ _ (column (traceMatrix phaseOrbit) zero (succ s) (pairT (succ s) Z))
    (RationalFiniteSum.sum_well_formed _ _ _) ?_
  ipra_enter [hi] using [subst_entry,subst_coordinateSum,subst_pairT,RationalFiniteFubini.subst_column]
  exact phase_orbit_constant _ _ _ hi

theorem phase_trace_sum_zero (s Z : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (sampleTrace phaseOrbit) (succ s) (pairT s (pairT (succ s) Z)) ≐
      scalarZero :=
  (rational_trace_sum _ _ _ _).eqSymm.eqTrans (phase_orbit_trace _ _)

#print axioms rational_trace_constant
#print axioms phase_orbit_constant
#print axioms phase_trace_sum_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
