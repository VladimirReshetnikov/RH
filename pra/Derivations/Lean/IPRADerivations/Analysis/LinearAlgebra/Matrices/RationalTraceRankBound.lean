import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuarterTurn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentBasis

/-! # Trace and row energy bound the rank of a rational matrix

Pair a matrix with the orthogonal projector onto its columns. The
pairing equals the trace of the matrix, and the squared norm of the
projector equals its rank. This works without any symmetry of the
original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalIdempotentBasis

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedProjector selected_projector)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic
  metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (hs_cauchy_schwarz)
open RationalOrthogonalBasis (le_of_natCode_le)
open RationalRealification (adjoint_id_metric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m u : PTm n}

theorem trace_rank (A m : PTm n) :
    Γ ⊢[PRAAx] rationalLE (multiply (matTrace A m) (matTrace A m))
      (multiply (natCode (rank A m)) (matTrace (matMul A (transpose A m m) m m m) m)) := by
  let I := identityMat m
  let P := selectedProjector I A m m
  have data := selected_projector (Γ := Γ) I A m m (sym m) (pivots m)
  have nz := symmetric_positive_nonzero I m (sym (Γ := Γ) m) (pivots m)
  have adj := metricAdjoint_eq_of_self_adjoint I P m nz data.andE₁.andE₂
  have cross := matTrace_congr_matEq (matEq_trans (matMul_congr_left A m m m adj)
    data.andE₂.andE₂)
  have tr := (matTrace_congr_matEq (matEq_trans (matMul_congr_left P m m m adj)
    data.andE₁.andE₁)).eqTrans data.andE₂.andE₁
  have norm := (matTrace_congr_matEq (matMul_congr_left A m m m
    (adjoint_id_metric (Γ := Γ) A m m))).eqTrans (matTrace_mul_cyclic _ _ m m)
  exact rationalLE_congr (multiply_congr cross cross) (multiply_congr tr norm)
    (hs_cauchy_schwarz I I P A m m (sym m) (pivots m) (sym m) (pivots m))

private theorem cancel (m u r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le (m*u*(m*u)) (r*(m*(m*u)))) : Γ ⊢[PRAAx] le u r := by
  ipra_cases (lt_or_le zero u) as [pos,z] with [hm,h]
  · refine Common.mul_cancel_le (Common.one_le_mul _ _ hm (Common.one_le_mul _ _ hm pos)) ?_
    ipra_le sl h
  exact le_trans z (zero_le _)

theorem rank_of_energy (hm : Γ ⊢[PRAAx] le one m)
    (tr : Γ ⊢[PRAAx] matTrace A m ≐ natCode (m*u))
    (energy : Γ ⊢[PRAAx] rationalLE (matTrace (matMul A (transpose A m m) m m m) m)
      (natCode (m*(m*u)))) :
    Γ ⊢[PRAAx] le u (rank A m) := by
  have h := transitive (trace_rank A m) (multiply_monotone _ _ _ (natCode_nonnegative _) energy)
  exact cancel m u _ hm (le_of_natCode_le (rationalLE_congr
    ((multiply_congr tr tr).eqTrans (natCode_multiply _ _)) (natCode_multiply _ _) h))

#print axioms trace_rank
#print axioms rank_of_energy

end LeanProofs.IPRA.Analysis.RationalIdempotentBasis
