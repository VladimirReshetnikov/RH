import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedEnergy

/-! # Pairwise energy of two maps

The trace of XX* YY* equals the squared Hilbert–Schmidt norm of X*Y.
Composing either map on the right with an orthogonal projector can
only decrease this overlap. -/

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

open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_right_projector_le rectMetricAdjoint_invol)
open private matMul_congr_matEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

def energy (G H X m s : PTm n) := matMul X (rectMetricAdjoint G H X m s) m s m

ipra_subst energy [subst_matMul,subst_rectMetricAdjoint]

def overlap (G H X Y m s : PTm n) :=
  matTrace (matMul (energy G H X m s) (energy G H Y m s) m m m) m

ipra_subst overlap [subst_matTrace,subst_matMul,subst_energy]

theorem overlap_eq (X Y : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] overlap G H X Y m s ≐
      hsNormSq H H (matMul (rectMetricAdjoint G H X m s) Y s m s) s s := by
  let D := rectMetricAdjoint G H X m s
  let E := rectMetricAdjoint G H Y m s
  let A := energy G H X m s
  have gn := symmetric_positive_nonzero G m gs gp
  have hn := symmetric_positive_nonzero H s hs hp
  have adj := matEq_trans (rectMetricAdjoint_mul H G H D Y s m s gn)
    (matMul_congr_right E s m s (rectMetricAdjoint_invol G H X m s gs gn hs hn))
  refine (matTrace_congr_matEq (matEq_symm (matMul_assoc A Y E m m s m))).eqTrans ?_
  refine (matTrace_mul_cyclic (matMul A Y m m s) E m s).eqTrans ?_
  apply matTrace_congr_matEq
  refine matEq_trans (matMul_congr_right E s m s (matMul_assoc X D Y m s m s)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc E X _ s m s s))
    (matMul_congr_left _ s s s (matEq_symm adj))

theorem overlap_right (X Y : PTm n) {G H Q m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) :
    Γ ⊢[PRAAx] rationalLE (overlap G H X (matMul Y Q m s s) m s) (overlap G H X Y m s) := by
  let D := rectMetricAdjoint G H X m s
  have h := hsNormSq_right_projector_le H H Q (matMul D Y s m s) s s hs hp hs hp hq
  exact rationalLE_congr
    ((hsNormSq_congr_matEq (matMul_assoc D Y Q s m s s)).eqTrans (overlap_eq X _ gs gp hs hp).eqSymm)
    (overlap_eq X Y gs gp hs hp).eqSymm h

theorem overlap_compression (X Y : PTm n) {G H Q m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) :
    Γ ⊢[PRAAx] rationalLE (overlap G H (matMul X Q m s s) (matMul Y Q m s s) m s)
      (overlap G H X Y m s) :=
  transitive (overlap_right _ Y gs gp hs hp hq)
    (rationalLE_congr (matTrace_mul_cyclic _ _ m m) (matTrace_mul_cyclic _ _ m m)
      (overlap_right Y X gs gp hs hp hq))

#print axioms overlap_compression

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
