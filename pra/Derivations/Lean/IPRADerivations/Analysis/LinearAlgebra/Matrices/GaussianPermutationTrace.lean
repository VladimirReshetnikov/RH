import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveAction

/-! # The sum along a translated diagonal

A row selection by π contributes K(π(j), j) to the trace at j.
The same formula applies to a compression by an arbitrary Gaussian
matrix W, with K the real part of W W*. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange)
open RationalArgmin (rationalEq_congr)
open RationalFiniteSum (sum sum_ext subst_sum term subst_term)
open RationalMatrixAlgebra (identityMat matMul subst_matMul)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matTrace)
open RationalProjectedEnergy.Regular (pointAction pointAction_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {π : PTm 2} {N z g u : PTm n}

namespace RationalPermutationMatrix

def translatedEntry (π : PTm 2) : PTm 2 :=
  cell (fstT (var 1)) (inst2 π (var 0) (sndT (var 1))) (var 0)

def translatedSum (π : PTm 2) (K N z : PTm n) := sum (translatedEntry π) N (pairT K z)

ipra_subst translatedSum [subst_sum]

theorem translatedEntry_at (π : PTm 2) (K z i : PTm n) :
    Γ ⊢[PRAAx] term (translatedEntry π) i (pairT K z) ≐ cell K (inst2 π i z) i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT K z] (translatedEntry π) ≐ _
  simp only [translatedEntry,subst_cell,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_cell,subst_inst2]

theorem trace_select (K : PTm n) (range : Γ ⊢[PRAAx] boundedRange π N z) :
    Γ ⊢[PRAAx] matTrace (matMul (matrix π N z) K N N N) N ≐ translatedSum π K N z := by
  apply sum_ext
  ipra_enter [hi] with [range] using [subst_term,subst_matMul,subst_matrix,subst_boundedRange]
  refine rationalEq_congr (.eqRefl _) (translatedEntry_at _ _ _ _).eqSymm ?_
  rw [term,inst2_diagSumBody]
  exact mul_at _ range hi hi

end RationalPermutationMatrix

namespace GaussianMatrixEnergy

open RationalPermutationMatrix (translatedSum trace_select)

theorem point_trace (W s : PTm n)
    (range : Γ ⊢[PRAAx] boundedRange π N (pairT g u)) :
    Γ ⊢[PRAAx] realTrace (inst2 (compressions (pointAction π)) g
      (orbitData (identityMat N) W N s (pairT N u))) s ≐
        translatedSum π (ambientKernel W N s) N (pairT g u) := by
  ipra_rw [compressions_at,pointAction_at] using [subst_realTrace,subst_compressed]
  exact (compression_trace _ _ _ _).eqTrans (trace_select _ range)

#print axioms point_trace

end GaussianMatrixEnergy

end LeanProofs.IPRA.Analysis
