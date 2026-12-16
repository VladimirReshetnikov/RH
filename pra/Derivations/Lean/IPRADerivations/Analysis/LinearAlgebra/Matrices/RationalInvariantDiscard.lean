import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorRow

/-! # Loss under a projector built from invariant coefficients

The same coefficient vector occurs in a row of the regular projector,
in the discarded operator and in the weighted defect. Only its value at
the row index is needed for the character bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (selfAdjoint_mul_adjoint_left rectMetricAdjoint_mul
  hsNormSq_congr_matEq hsNormSq_left_projector_le)
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (orthProjector_complement)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)open RationalMatrixAverages (weighted weightedTrace weightedDefect weighted_trace weighted_compression
  trace_at)
open RationalAlgebra (multiply_congr)
open RationalSignedPairing (dot dot_at invariant squares mean meanData mean_bound)
open RationalFiniteSum (termwiseEq sum_ext subst_term)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalSyntheticBounds (natCode_congr)

open RationalDivision (multiply_rationalEq_congr rationalEq_refl rationalEq_symm)

theorem discarded_of_invariant (c U B : PTm 2) {p q : PTm 2}
    {G H P A m s b N w x y M i K z : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hb : Γ ⊢[PRAAx] le one b)
    (sum : Γ ⊢[PRAAx] matEq (matSub (identityMat m) P m m) (weighted c U N w x m) m m)
    (hi : Γ ⊢[PRAAx] lt i N) (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (row : Γ ⊢[PRAAx] isRow c M N i w)
    (small : Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 c i w)) (natCode one))
    (hK : Γ ⊢[PRAAx] le one K) (inv : Γ ⊢[PRAAx] invariant p q c N K w z)
    (chars : Γ ⊢[PRAAx] rationalLE (squares (mean p (character B)) N (meanData K z (pairT y s)))
      (natCode (two*(s*s))))
    (err : Γ ⊢[PRAAx] smallError H
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s b) :
    Γ ⊢[PRAAx] discardedBound G H P A m s (pw b (num 4)) (two*s) := by
  have sq := projector_row hi sym idem row
  refine discarded_of_sums c U B gs gp hs hp pr hb sum ?_ err
  exact trace_from_mean B hK inv
    (rationalLE_congr (multiply_rationalEq_congr (rationalEq_refl _) (rationalEq_symm sq))
      (.eqRefl _) small) chars

#print axioms discarded_of_invariant

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
