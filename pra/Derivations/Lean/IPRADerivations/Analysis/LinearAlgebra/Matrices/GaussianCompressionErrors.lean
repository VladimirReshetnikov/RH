import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSampledAverages

/-! # Gaussian models for the Gram and weighted errors

For a source W and a real ambient action U the unaveraged errors
are W* G Uᵢ W − Tᵢ. Their Gaussian weighted sum represents the
rational weighted defect. The Gram error uses U = 1 and T = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalSyntheticBounds (natCode)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron matKron_id)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData defect_at subst_defectData weightedDefect)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint)
open RationalProjectedEnergy (repeatAction repeatData repeatAction_at subst_repeatData gramOp)
open RationalRealification (realify real_action adjoint_product doubleMetric subst_doubleMetric
  realify_id realify_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V T : PTm 2}
  {G W m s N u v t X Y A B : PTm n}

theorem realizes_sub
    (x : Γ ⊢[PRAAx] matEq X (realified A m s) (m*two) (s*two))
    (y : Γ ⊢[PRAAx] matEq Y (realified B m s) (m*two) (s*two)) :
    Γ ⊢[PRAAx] matEq (matSub X Y (m*two) (s*two))
      (realified (SpreadCodedMatrixAlgebra.matSub A B m s) m s) (m*two) (s*two) :=
  matEq_trans (matSub_congr_matEq x y) (matEq_trans (realify_sub _ _ _ _ _ _)
    (matEq_symm (realified_of_parts (parts_sub (coordinates _ _ _) (coordinates _ _ _)))))

def sourceMetric (s : PTm n) := doubleMetric (identityMat s) s

def sourceAdjoint (G W m s : PTm n) :=
  rectMetricAdjoint (doubleMetric G m) (sourceMetric s) (realified W m s) (m*two) (s*two)

ipra_subst sourceMetric [subst_doubleMetric,subst_identityMat]
ipra_subst sourceAdjoint [subst_rectMetricAdjoint,subst_doubleMetric,subst_sourceMetric,subst_realified]

theorem compressed_realified (G W U m s : PTm n) :
    let A := realified W m s
    let L := sourceAdjoint G W m s
    let V := matKron U (identityMat two) m m two two
    Γ ⊢[PRAAx] matEq (matMul (matMul L V (s*two) (m*two) (m*two)) A (s*two) (m*two) (s*two))
      (realified (compressed G W U m s) s s) (s*two) (s*two) := by
  intro A L V
  let X := RationalGaussianProduct.project W m s
  let Y := imaginary W m s
  have e := real_action (Γ := Γ) U X Y m m s
  have a := adjoint_product (Γ := Γ) G X Y (matMul U X m m s) (matMul U Y m m s) m s (sym s) (pivots s)
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right L _ _ _ e) ?_)
  exact matEq_trans a (matEq_symm (realified_of_parts (compressed_parts G U (coordinates W m s))))

def gramError (G W m s : PTm n) :=
  SpreadCodedMatrixAlgebra.matSub (compressed G W (identityMat m) m s)
    (SpreadCodedMatrixAlgebra.matId s) s s

ipra_subst gramError [SpreadCodedMatrixAlgebra.subst_matSub,subst_compressed,subst_identityMat,
  SpreadCodedMatrixAlgebra.subst_matId]

theorem gramError_realified (G W m s : PTm n) :
    let k := s*two
    let A := realified W m s
    let Q := gramOp (doubleMetric G m) (sourceMetric s) A (m*two) k
    Γ ⊢[PRAAx] matEq (matSub Q (identityMat k) k k)
      (realified (gramError G W m s) s s) k k := by
  intro k A Q
  refine realizes_sub ?_ ?_
  · refine matEq_trans ?_ (compressed_realified _ _ _ _ _)
    refine matMul_congr_left A _ _ _ (matEq_symm ?_)
    exact matEq_trans (matMul_congr_right _ _ _ _ (matKron_id m two)) (matMul_id_right _ _ _)
  · exact matEq_symm (matEq_trans (realified_of_parts (parts_id s)) (realify_id s))

def errors (U T : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let s := sndT (fstT (sndT z))
  SpreadCodedMatrixAlgebra.matSub (inst2 (compressions U) (var 0) z)
    (inst2 T (var 0) (sndT (var 1))) s s

def errorData (G W m s u t : PTm n) := pairT (orbitData G W m s u) t

ipra_subst errorData [subst_orbitData]

theorem errors_at (U T : PTm 2) (G W m s u t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (errors U T) i (errorData G W m s u t) ≐
      SpreadCodedMatrixAlgebra.matSub (compressed G W (inst2 U i u) m s) (inst2 T i t) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,errorData G W m s u t] (errors U T) ≐ _
  simp only [errors,SpreadCodedMatrixAlgebra.subst_matSub,subst_inst2,subst_sndT,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [errorData,orbitData,SpreadCodedMatrixAlgebra.subst_matSub,subst_inst2]
  ipra_rw [compressions_at _ _ _ _ _ _ _] using [SpreadCodedMatrixAlgebra.subst_matSub]

theorem realizes_errors (U : PTm 2) (G W m u : PTm n) (h : Γ ⊢[PRAAx] realizes V T s N v t) :
    Γ ⊢[PRAAx] realizes (defectBody (repeatAction U) V) (errors U T) s N
      (defectData (sourceAdjoint G W m s) (realified W m s) (s*two) (m*two) (repeatData m two u) v)
      (errorData G W m s u t) := by
  unfold realizes
  ipra_enter [hi] with [h] using [subst_realizes,subst_matEq,subst_realified,subst_sourceAdjoint,
    subst_inst2,subst_defectData,subst_repeatData,subst_errorData]
  ipra_rw [defect_at _ _ _ _ _ _ _ _ _,repeatAction_at _ _ _ _ _,errors_at _ _ _ _ _ _ _ _ _]
    using [subst_matEq,subst_matSub,subst_matMul,subst_realified]
  exact realizes_sub (compressed_realified _ _ _ _ _) (realizes_at h hi)

theorem weighted_errors (c U : PTm 2) (G W m w u : PTm n)
    (h : Γ ⊢[PRAAx] realizes V T s N v t) :
    Γ ⊢[PRAAx] matEq (weightedDefect c (repeatAction U) V (sourceAdjoint G W m s)
      (realified W m s) (s*two) (m*two) N w (repeatData m two u) v)
      (realified (average c (errors U T) N w (errorData G W m s u t) s) s s) (s*two) (s*two) :=
  weighted_of_realizes c w (realizes_errors U G W m u h)

#print axioms compressed_realified
#print axioms gramError_realified
#print axioms realizes_errors
#print axioms weighted_errors

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
