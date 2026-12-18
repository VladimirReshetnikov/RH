import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationRows

/-! # Rotation estimates in real and imaginary coordinates

A complex residual has twice its squared norm after realification.
The dimension is doubled as well, so a relative row estimate retains
its scale. The absolute test on I − V*V pays an extra factor of two. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_nonnegative)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply multiply_monotone subst_multiply add subst_add)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGaussianEmbedding (scalarOne)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalMatrixFamilies (isometryDefect)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq hsNormSq_congr_matEq
  rectMetricAdjoint_congr_matEq)
open RationalNaturalProducts (multiply_interchange)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H m s X Y A B P Q V W U D c a : PTm n}

/-- Squared Hilbert–Schmidt norm on a pair representing X + iY. -/
def energy (G H X Y m s : PTm n) :=
  add (hsNormSq G H X m s) (hsNormSq G H Y m s)

def doubleMetric (H s : PTm n) := matKron H (identityMat two) s s two two

ipra_subst energy [subst_add,subst_hsNormSq]
ipra_subst doubleMetric [subst_matKron,subst_identityMat]

theorem energy_of_realify (G : PTm n) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (e : Γ ⊢[PRAAx] matEq U (realify X Y m s) (m*two) (s*two)) :
    Γ ⊢[PRAAx] hsNormSq (doubleMetric G m) (doubleMetric H s) U (m*two) (s*two) ≐
      multiply (natCode two) (energy G H X Y m s) :=
  (hsNormSq_congr_matEq e).eqTrans (hsNormSq_realify G X Y m hs hp)

theorem relative_bound (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (e : Γ ⊢[PRAAx] matEq U (realify X Y m s) (m*two) (s*two))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (energy G H X Y m s)) (natCode a)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D)
      (hsNormSq (doubleMetric G m) (doubleMetric H s) U (m*two) (s*two))) (natCode (a*two)) :=
  rationalLE_congr ((multiply_interchange _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (energy_of_realify G hs hp e).eqSymm))
    ((multiply_commutative _ _).eqTrans (natCode_multiply _ _))
    (multiply_monotone _ _ _ (natCode_nonnegative two) bound)

def discrepancyEnergy (H X Y A B P Q s : PTm n) :=
  energy H H (matSub (productReal X Y A B s s s) P s s)
    (matSub (productImag X Y A B s s s) Q s s) s s

def isometryEnergy (H X Y s : PTm n) :=
  energy H H (matSub (identityMat s) (realPart H H X Y X Y s s s) s s)
    (matSub (zeroMat s s) (imagPart H H X Y X Y s s s) s s) s s

ipra_subst discrepancyEnergy [subst_energy,subst_matSub,subst_productReal,subst_productImag]
ipra_subst isometryEnergy [subst_energy,subst_matSub,subst_identityMat,subst_zeroMat,subst_realPart,
  subst_imagPart]

/-- The three matrices may have different rational codes from their
realifications, for example after normalization or finite summation. -/
theorem discrepancy_bound (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (v : Γ ⊢[PRAAx] matEq V (realify X Y s s) (s*two) (s*two))
    (w : Γ ⊢[PRAAx] matEq W (realify A B s s) (s*two) (s*two))
    (u : Γ ⊢[PRAAx] matEq U (realify P Q s s) (s*two) (s*two))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D)
      (discrepancyEnergy H X Y A B P Q s)) (natCode s)) :
    let t := s*two
    let K := doubleMetric H s
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D)
      (hsNormSq K K (matSub (matMul V W t t t) U t t) t t)) (natCode t) := by
  refine relative_bound hs hp ?_ bound
  have mul := matEq_trans (matMul_congr_left W _ _ _ v) (matMul_congr_right _ _ _ _ w)
  exact matEq_trans (matSub_congr_matEq (matEq_trans mul (realify_mul _ _ _ _ _ _ _)) u)
    (realify_sub _ _ _ _ _ _)

theorem isometry_bound (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (v : Γ ⊢[PRAAx] matEq V (realify X Y s s) (s*two) (s*two))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*(c*c)))
      (isometryEnergy H X Y s)) scalarOne) :
    let t := s*two
    let K := doubleMetric H s
    Γ ⊢[PRAAx] rationalLE (multiply (multiply (natCode c) (natCode c))
      (hsNormSq K K (isometryDefect K V t) t t)) scalarOne := by
  intro t K
  have mul := matEq_trans (matMul_congr_left V _ _ _
      (rectMetricAdjoint_congr_matEq (G₁ := K) (G₂ := K) v))
    (matMul_congr_right _ _ _ _ v)
  have e := matEq_trans (matSub_congr_matEq (matEq_symm (realify_id s))
    (matEq_trans mul (adjoint_product H X Y X Y s s hs hp))) (realify_sub _ _ _ _ _ _)
  have norm : Γ ⊢[PRAAx] hsNormSq K K (isometryDefect K V t) t t ≐
      multiply (natCode two) (isometryEnergy H X Y s) :=
    energy_of_realify H hs hp e
  refine rationalLE_congr (Prf.eqSymm ((multiply_congr (natCode_multiply _ _) norm).eqTrans
    ((multiply_interchange _ _ _).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr (natCode_multiply _ _) (.eqRefl _)))))) (.eqRefl _) bound

#print axioms relative_bound
#print axioms discrepancy_bound
#print axioms isometry_bound

end LeanProofs.IPRA.Analysis.RationalRealification
