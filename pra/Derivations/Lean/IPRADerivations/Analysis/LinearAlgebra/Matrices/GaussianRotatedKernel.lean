import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedSampleCover
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianReflectedKernelSum

/-! # Moving the circle character into the quadrature weights

The character depends on the grid point and the shared dimensions.
Use it with any weight program, including one varying on the grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianBalancedRadiusSyntax (unit)
open GaussianExponentialPolynomialSum (tableData)
open GaussianMinorProjection (fits)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalOrbitMoments (circleRows tag tag_at gridData sample)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalRelativeNormAlgebra (kernelSum reflects reflect_kernel)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (d : Data) : PTm 2 :=
  let j := fstT (var 1)
  let s := sndT (var 1)
  power (entry (sndT (sndT (sndT s))) j) (weightSum d (fstT s))

def weights (d : Data) (W : PTm 2) := point (qmul (phase d) W)

theorem phase_at (d : Data) (m r i j x K N k l : PTm n) :
    Γ ⊢[PRAAx] inst2 (phase d) i (inst2 tag j (gridData m r K N x k l)) ≐
      power (entry (circleRows k l) j) (weightSum d x) := by
  rw [tag_at]
  ipra_eval! [phase,gridData,tableData,subst_power,subst_entry,subst_weightSum]

theorem grid_reflection (d : Data) (M x K N k l : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x) :
    Γ ⊢[PRAAx] reflects (sample (familyCode d)) (phase d) (rawSample d) tag
      (unit (succ k)) M (gridData (degreeSum d x) (width d x) K N x k l) := by
  unfold reflects GaussianRationalRelativeNormAlgebra.reflectsAt
  ipra_enter [hj,_hi] with [h]
  ipra_scope [j,i] sh Δ shifting [x,K,N,k,l]
  have raw := raw_sample_at (Γ := Δ) d (degreeSum d x') (width d x') i j x' K' N' k' l'
  exact (rotated_sample d i j x' K' N' k' l' h hj).eqTrans
    (qmul_congr (phase_at d _ _ _ _ _ _ _ _ _).eqSymm (point_congr raw.eqSymm))

theorem rotated_kernel (d : Data) (W : PTm 2) (M x K N k l : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x) :
    let s := gridData (degreeSum d x) (width d x) K N x k l
    Γ ⊢[PRAAx] kernelSum (sample (familyCode d)) W tag (unit (succ k)) M s ≐
      point (kernelSum (rawSample d) (weights d W) tag (unit (succ k)) M s) :=
  reflect_kernel W (grid_reflection d M x K N k l h)

#print axioms phase_at
#print axioms grid_reflection
#print axioms rotated_kernel

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
