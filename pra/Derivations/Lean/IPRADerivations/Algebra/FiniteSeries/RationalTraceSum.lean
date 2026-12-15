import IPRADerivations.Algebra.FiniteSeries.RationalTraceScaling
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! # Trace of a sum of coordinate vectors

Sum each coordinate before applying the rational trace. Interchanging
the sample and coordinate indices recovers the sum of the traces. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Analysis
open RationalFiniteFubini (column columnSumBody column_sum_at row_sum_at rowFirst)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalFiniteSum (sum)
open RationalAlgebra (multiply_congr multiply_commutative negative_congr add_congr negative_minus_multiply
  minusOne subst_minusOne)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalSumAdditivity (added_term sum_additive)
open RationalNaturalFractions (inverseNat subst_inverseNat)
open GaussianRationalSyntheticBounds (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : PTm 2)

def traceMatrix : PTm 3 := entry (inst2 g (var 0) (var 2)) (var 1)

def coordinateSum (T m u : PTm n) :=
  sequence (columnSumBody (traceMatrix g)) m (pairT T u)
ipra_subst coordinateSum [subst_sequence]

theorem coordinate_sum_at (T m u i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coordinateSum g T m u) i ≐ column (traceMatrix g) i T u :=
  (sequence_decode _ hi).eqTrans (column_sum_at _ _ _ _)

theorem coordinate_sum_one (T m u : PTm n) :
    Γ ⊢[PRAAx] rationalAtOne (coordinateSum g T m u) m ≐ rowFirst (traceMatrix g) T m u := by
  refine Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _).eqSymm
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_coordinateSum,subst_pairT]
  simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (coordinate_sum_at _ _ _ _ _ hi).eqTrans (column_sum_at _ _ _ _).eqSymm

theorem trace_matrix_at (i j u : PTm n) :
    Γ ⊢[PRAAx] inst3 (traceMatrix g) i j u ≐ entry (inst2 g i u) j := by
  ipra_eval [traceMatrix,subst_entry,subst_inst2]

theorem trace_matrix_row (i m u : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (traceMatrix g) i m u ≐ rationalAtOne (inst2 g i u) m := by
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_inst2,subst_pairT]
  rw [← GaussianRationalFubini.row_body_at]
  refine (GaussianRationalFubini.row_entry _ _ _ _).eqTrans ?_
  simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact trace_matrix_at _ _ _ _

def sampleTrace : PTm 2 :=
  rationalTrace (inst2 g (var 0) (sndT (var 1))) (fstT (var 1))

theorem sample_trace_at (i t u : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampleTrace g) i (pairT t u) ≐ rationalTrace (inst2 g i u) t := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT t u] (sampleTrace g) ≐ _
  simp only [sampleTrace,subst_inst2,subst_rationalTrace,subst_sndT,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rationalTrace (inst2 g (var 0) (var 1)) (var 2) : PTm 3)
    with [.eqRefl i,snd_pair t u,fst_pair t u] using [subst_rationalTrace,subst_inst2]

theorem rational_trace_sum (T t u : PTm n) :
    Γ ⊢[PRAAx] rationalTrace (coordinateSum g T (succ t) u) t ≐
      sum (sampleTrace g) T (pairT t u) := by
  unfold rationalTrace RationalNaturalFractions.unitWeight
  have head := (multiply_commutative _ _).eqTrans ((multiply_congr (.eqRefl (natCode (succ t)))
    (coordinate_sum_at g T _ u zero (Common.one_le_succ t) (Γ := Γ))).eqTrans
    (sum_homogeneous _ _ _ _).eqSymm)
  have rest := (negative_congr (coordinate_sum_one g T (succ t) u (Γ := Γ))).eqTrans
    ((negative_minus_multiply _).eqTrans (sum_homogeneous _ _ _ _).eqSymm)
  refine (multiply_commutative _ _).eqTrans ((multiply_congr (.eqRefl _) (add_congr head rest)).eqTrans ?_)
  refine (multiply_congr (.eqRefl _) (sum_additive _ _ _ _ _).eqSymm).eqTrans ?_
  refine (sum_homogeneous _ _ _ _).eqSymm.eqTrans ?_
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_natCode,subst_minusOne,
    RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]
  refine (scaled_term _ _ _ _).eqTrans (Prf.eqTrans ?_ (sample_trace_at g _ _ _).eqSymm)
  refine (multiply_commutative _ _).eqTrans (multiply_congr ?_ (.eqRefl _))
  refine (added_term _ _ _ _ _).eqTrans (add_congr ?_ ?_)
  · refine (scaled_term _ _ _ _).eqTrans ((multiply_commutative _ _).eqTrans ?_)
    refine multiply_congr ?_ (.eqRefl _)
    exact (column_entry _ _ _ _).eqTrans (trace_matrix_at _ _ _ _)
  · refine (scaled_term _ _ _ _).eqTrans ((negative_minus_multiply _).eqSymm.eqTrans ?_)
    exact negative_congr ((row_sum_at _ _ _ _).eqTrans (trace_matrix_row _ _ _ _))

#print axioms coordinate_sum_one
#print axioms trace_matrix_row
#print axioms rational_trace_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
