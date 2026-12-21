import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic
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
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities
  (orthProjector subst_orthProjector rectMetricAdjoint subst_rectMetricAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (rectMetricAdjoint_mul hsNormSq_congr_matEq)

open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic)
open RationalMetricTraceInequalities (hsNormSq hsInner hsNormSq_right_projector_le rectMetricAdjoint_invol)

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
  have gn := symmetric_positive_nonzero G m gs gp
  have hn := symmetric_positive_nonzero H s hs hp
  unfold overlap energy hsNormSq hsInner
  ipra_mat_trace [rectMetricAdjoint_mul H G H (rectMetricAdjoint G H X m s) Y s m s gn,
    rectMetricAdjoint_invol G H X m s gs gn hs hn]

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
