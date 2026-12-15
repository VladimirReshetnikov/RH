import IPRADerivations.Algebra.FiniteSeries.RationalPhaseTransform

/-! # Fourier inversion of a rational trace at prime length

Exchange the input index and the frequency index. For fixed input
the inner sum is the character kernel. For fixed frequency it is the
trace of the Fourier value multiplied by the inverse phase. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (unitWeight inverseNat subst_inverseNat)
open RationalFiniteFubini (column rowFirst row_sum_at column_sum_at)
open GaussianRationalFubini (row_entry column_entry)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalSumLinearity (sum_homogeneous scaled_term)
open RationalKernel (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def kernelCell : PTm 3 :=
  let s := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let Y := sndT (var 2)
  inst2 frequencyBody (var 1) (frequencyData s (frequencyGap (succ s) (var 0) b) (entry Y (var 0)))

private theorem kernel_cell_at (s b Y a i : PTm n) :
    Γ ⊢[PRAAx] inst3 kernelCell a i (pairT (pairT s b) Y) ≐
      inst2 frequencyBody i (frequencyData s (frequencyGap (succ s) a b) (entry Y a)) := by
  have d := fst_pair (Γ := Γ) (pairT s b) Y
  ipra_congr (inst2 frequencyBody (var 0) (frequencyData (var 1)
      (frequencyGap (succ (var 1)) (var 2) (var 3)) (entry (var 4) (var 2))) : PTm 5)
    with [.eqRefl i,d.fstE,.eqRefl a,d.sndE,snd_pair (pairT s b) Y]
    using [inst3,kernelCell,subst_inst2,subst_frequencyData,subst_frequencyGap,subst_entry]

private theorem kernel_row (s b Y a : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row kernelCell a (succ s) (pairT (pairT s b) Y) ≐
      frequencySum s (frequencyGap (succ s) a b) (entry Y a) := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_frequencyData,subst_frequencyGap,subst_entry]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry _ _ _ _).eqTrans (kernel_cell_at _ _ _ _ _)

private theorem sum_rows (s b Y : PTm n) (hp : Γ ⊢[PRAAx] prime (succ s))
    (hb : Γ ⊢[PRAAx] lt b (succ s)) :
    Γ ⊢[PRAAx] unitWeight (rowFirst kernelCell (succ s) (succ s) (pairT (pairT s b) Y)) (succ s) ≐
      rationalTrace (entry Y b) s := by
  refine (multiply_commutative _ _).eqTrans
    ((sum_homogeneous _ _ (inverseNat (succ s)) _).eqSymm.eqTrans
      (Prf.eqTrans ?_ (phase_kernel_select s b Y hp hb)))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_ha] using [subst_pairT,subst_inverseNat]
  refine (scaled_term _ _ _ _).eqTrans (Prf.eqTrans ?_ (kernel_term _ _ _ _).eqSymm)
  exact (multiply_congr (.eqRefl _) ((row_sum_at _ _ _ _).eqTrans (kernel_row _ _ _ _))).eqTrans
    (multiply_commutative _ _)

private theorem kernel_column (s b Y i : PTm n) :
    Γ ⊢[PRAAx] column kernelCell i (succ s) (pairT (pairT s b) Y) ≐
      rationalTrace (phaseVector (succ s) (inversePhase (succ s) b i) (phaseTransform (succ s) Y i)) s := by
  ipra_rw [inverse_phase_transform (succ s) b Y i (Common.one_le_succ s)] using [subst_rationalTrace]
  refine Prf.eqTrans ?_ (rational_trace_sum _ _ _ _).eqSymm
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_ha] using [subst_pairT]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((kernel_cell_at _ _ _ _ _).eqTrans
    ((frequency_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (sample_trace_at _ _ _ _).eqSymm)))
  ipra_rw [shifted_transform_term] using [subst_rationalTrace]

def inverseTransformBody : PTm 2 :=
  let s := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  phaseVector (succ s) (inversePhase (succ s) b (var 0))
    (phaseTransform (succ s) (sndT (var 1)) (var 0))

theorem inverse_transform_term (s b Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseTransformBody i (pairT (pairT s b) Y) ≐
      phaseVector (succ s) (inversePhase (succ s) b i) (phaseTransform (succ s) Y i) := by
  have d := fst_pair (Γ := Γ) (pairT s b) Y
  ipra_congr (phaseVector (succ (var 0)) (inversePhase (succ (var 0)) (var 1) (var 2))
      (phaseTransform (succ (var 0)) (var 3) (var 2)) : PTm 4)
    with [d.fstE,d.sndE,.eqRefl i,snd_pair (pairT s b) Y]
    using [inst2,inverseTransformBody,subst_phaseVector,subst_inversePhase,subst_phaseTransform]

theorem phase_inversion (s b Y : PTm n) (hp : Γ ⊢[PRAAx] prime (succ s))
    (hb : Γ ⊢[PRAAx] lt b (succ s)) :
    Γ ⊢[PRAAx] unitWeight (rationalTrace
      (coordinateSum inverseTransformBody (succ s) (succ s) (pairT (pairT s b) Y)) s) (succ s) ≐
      rationalTrace (entry Y b) s := by
  refine Prf.eqTrans ?_ (sum_rows s b Y hp hb)
  refine multiply_congr ((rational_trace_sum _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _).eqSymm)) (.eqRefl _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT]
  refine (sample_trace_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((column_sum_at _ _ _ _).eqTrans (kernel_column _ _ _ _)).eqSymm)
  ipra_rw [inverse_transform_term] using [subst_rationalTrace]

#print axioms phase_inversion

end LeanProofs.IPRA.Algebra.FiniteSeries
