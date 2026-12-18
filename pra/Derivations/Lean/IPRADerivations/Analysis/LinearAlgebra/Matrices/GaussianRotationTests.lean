import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixMoment

/-! # Sampled rotation tests from Gaussian entry estimates

For a coordinate metric each bound concerns the sum of squared
moduli of a single Gaussian matrix. The admissible size for the
isometry defect is absolute, while the row residual is measured
relative to the complex source dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGaussianEmbedding (subst_scalarOne)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixFamilies (isometryDefect subst_isometryDefect uniformDefects rowDiscrepancies
  output output_at parameters subst_parameters subst_mix)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMetricTraceInequalities (subst_hsNormSq hsNormSq_congr_matEq)
open RationalRealification (realify subst_realify pairedRows pairedRows_at subst_pairedRows
  productReal productImag subst_productReal subst_productImag realPart imagPart subst_realPart
  subst_imagPart isometry_bound discrepancy_bound)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y V P Q R F T : PTm 2}
  {H M W A B s J N x y v p q r α t D c i a : PTm n}

def levelBounds (T : PTm 2) (s J t D a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalLE (multiply (natCode (Syn.shift D))
      (total (inst2 T (var 0) (Syn.shift t)) (Syn.shift s) (Syn.shift s))) (natCode (Syn.shift a)))

def defectParts (T X Y s : PTm n) :=
  let I := identityMat s
  parts T (matSub I (realPart I I X Y X Y s s s) s s)
    (matSub (zeroMat s s) (imagPart I I X Y X Y s s s) s s) s s

def residualParts (T X Y A B P Q s : PTm n) :=
  parts T (matSub (productReal X Y A B s s s) P s s)
    (matSub (productImag X Y A B s s s) Q s s) s s

def defectMatrices (T X Y : PTm 2) (s J t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ defectParts (inst2 T (var 0) (Syn.shift t))
    (inst2 X (var 0) (Syn.shift x)) (inst2 Y (var 0) (Syn.shift y)) (Syn.shift s))

def residualMatrices (T X Y P Q : PTm 2) (A B s J t x y p q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ residualParts (inst2 T (var 0) (Syn.shift t))
    (inst2 X (var 0) (Syn.shift x)) (inst2 Y (var 0) (Syn.shift y)) (Syn.shift A) (Syn.shift B)
    (inst2 P (var 0) (Syn.shift p)) (inst2 Q (var 0) (Syn.shift q)) (Syn.shift s))

ipra_subst levelBounds [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,
  subst_natCode,subst_total,subst_inst2]
ipra_subst defectParts [subst_parts,subst_matSub,subst_identityMat,subst_realPart,subst_imagPart,
  subst_zeroMat]
ipra_subst residualParts [subst_parts,subst_matSub,subst_productReal,subst_productImag]
ipra_subst defectMatrices [Syn.shift_subst,Syn.subst_shift,subst_defectParts,subst_inst2]
ipra_subst residualMatrices [Syn.shift_subst,Syn.subst_shift,subst_residualParts,subst_inst2]

theorem levelBounds_at (h : Γ ⊢[PRAAx] levelBounds T s J t D a) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total (inst2 T i t) s s)) (natCode a) := by
  ipra_elim h at i with [hi] using [levelBounds,subst_rationalLE,subst_multiply,subst_natCode,
    subst_total,subst_inst2]

theorem uniformDefects_of_totals
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (rep : Γ ⊢[PRAAx] pairedRows V X Y s J v x y)
    (defects : Γ ⊢[PRAAx] defectMatrices T X Y s J t x y)
    (bound : Γ ⊢[PRAAx] levelBounds T s J t (two*(c*c)) one) :
    Γ ⊢[PRAAx] uniformDefects V H c (s*two) J v := by
  unfold uniformDefects
  ipra_enter [hi] with [h,rep,bound] using [subst_levelBounds,subst_matEq,subst_identityMat,subst_pairedRows,
    subst_rationalLE,subst_hsNormSq,subst_isometryDefect,subst_inst2,subst_multiply,
    subst_natCode,subst_scalarOne]
  ipra_scope i sh Δ shifting [H,s,v]
  let Z := inst2 V i v'
  let k := s'*two
  have m := adjoint_to_double Z h
  have e := matSub_congr_matEq (matEq_refl (identityMat k) k k) (matMul_congr_left Z k k k m)
  have norm := (norm_to_double (isometryDefect H' Z k) h).eqTrans (hsNormSq_congr_matEq e)
  refine rationalLE_congr (multiply_congr (.eqRefl _) norm.eqSymm) (.eqRefl _)
    (isometry_bound (sym s') (pivots s') (pairedRows_at rep hi) ?_)
  exact rationalLE_congr (multiply_congr (.eqRefl _)
    (energy_eq_total (defects.allOpen.wk.impE hi)).eqSymm) (.eqRefl _) (levelBounds_at bound hi)

theorem rowDiscrepancies_of_totals
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (rot : Γ ⊢[PRAAx] pairedRows V X Y s J v x y)
    (w : Γ ⊢[PRAAx] matEq W (realify A B s s) (s*two) (s*two))
    (out : Γ ⊢[PRAAx] pairedRows (moved F (output R)) P Q s J
      (pairT α (parameters M N (s*two) r)) p q)
    (residuals : Γ ⊢[PRAAx] residualMatrices T X Y P Q A B s J t x y p q)
    (bound : Γ ⊢[PRAAx] levelBounds T s J t D s) :
    Γ ⊢[PRAAx] rowDiscrepancies R F V H H M W (s*two) N J r α v D (s*two) := by
  unfold rowDiscrepancies
  ipra_enter [hi] with [h,rot,w,out] using [subst_matEq,subst_identityMat,subst_pairedRows,
    subst_realify,subst_rationalLE,subst_hsNormSq,subst_matSub,subst_matMul,subst_inst2,
    subst_multiply,subst_natCode,subst_parameters,subst_mix]
  refine rationalLE_congr (multiply_congr (.eqRefl _) (norm_to_double _ h).eqSymm) (.eqRefl _)
    (discrepancy_bound (sym _) (pivots _) (pairedRows_at rot hi) w
      (matEq_trans (matEq_of_eq ((moved_at _ _ _ _ _).eqTrans (output_at _ _ _ _ _ _)).eqSymm)
        (pairedRows_at out hi)) ?_)
  exact rationalLE_congr (multiply_congr (.eqRefl _)
      (energy_eq_total (residuals.allOpen.wk.impE hi)).eqSymm) (.eqRefl _) (bound.allOpen.wk.impE hi)

#print axioms uniformDefects_of_totals
#print axioms rowDiscrepancies_of_totals

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
