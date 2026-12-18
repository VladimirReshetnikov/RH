import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionExtension

/-! # Recovering the two row contributions from an operator

The residual columns are (I − P) H⁻¹ Rᵀ. This definition works for
rectangular R. To certify the extension, it suffices to check that these
columns belong to im E and that some Tᵢ kills them. Neither invariance
of im E nor commutation with a test is needed for this criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.Analysis.RationalSectionAgreement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat subst_zeroMat matAdd_congr_matEq matAdd_comm)
open RationalInnerInverse (agrees inImage subst_inImage)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricGram metricProjector_mul_V
  metricComplementProjector metricComplement_self_adjoint subst_metricProjector matSub
  matMul_sub_right matSub_congr_matEq matAdd_sub_cancel subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_symmetric
  symmetric_to_matEq_transpose symmetric_of_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {H V E T m k d h N i A R r : PTm n}

def rowColumns (H R m r : PTm n) := matMul (ratInv H m) (transpose R r m) m m r

def residual (H V R m k r : PTm n) :=
  matMul (metricComplementProjector H V m k) (rowColumns H R m r) m m r

def coefficients (H V R m k r : PTm n) :=
  matMul (matMul R V r m k) (ratInv (metricGram H V m k) k) r k k

ipra_subst rowColumns [subst_matMul,subst_ratInv,subst_transpose]
ipra_subst residual [subst_matMul,metricComplementProjector,subst_matSub,subst_identityMat,
  subst_metricProjector,subst_rowColumns]

theorem dual_columns (R r : PTm n)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m)) :
    Γ ⊢[PRAAx] matEq (dual H (rowColumns H R m r) m r) R r m := by
  let J := ratInv H m
  have js := symmetric_to_matEq_transpose (ratInv_symmetric H m (symmetric_of_matEq_transpose sym) hn)
  have tr := matEq_trans (transpose_matMul J (transpose R r m) m m r)
    (matEq_trans (matMul_congr_left _ r m m (transpose_transpose R r m))
      (matMul_congr_right R r m m js))
  exact matEq_trans (matMul_congr_left H r m m tr)
    (matEq_trans (matMul_assoc R J H r m m m) (matEq_trans
      (matMul_congr_right R r m m (ratInv_mul_left H m hn)) (matMul_id_right R r m)))

theorem dual_residual (R r : PTm n)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] matEq (dual H (residual H V R m k r) m r)
      (matSub R (matMul R (metricProjector H V m k) r m m) r m) r m := by
  have adj := metricComplement_self_adjoint _ _ _ _ (symmetric_of_matEq_transpose sym) nz
  exact matEq_trans (matEq_symm (dual_action _ _ adj))
    (matEq_trans (matMul_congr_left _ r m m (dual_columns R r sym hn))
      (matEq_trans (matMul_sub_right R _ _ r m m) (matSub_congr_matEq (matMul_id_right R r m)
        (matEq_refl _ r m))))

theorem decompose_rows (R r : PTm n)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] matEq R (mixedRows H V (coefficients H V R m k r) (residual H V R m k r)
      m k r) r m := by
  let J := ratInv (metricGram H V m k) k
  let D := dual H V m k
  have proj := matEq_trans (matMul_assoc (Γ := Γ) (matMul V J m k k) (transpose V m k) H m k m m)
    (matMul_assoc V J D m k k m)
  have act := matEq_trans (matMul_assoc (matMul R V r m k) J D r k k m)
    (matEq_trans (matMul_assoc R V _ r m k m) (matMul_congr_right R r m m (matEq_symm proj)))
  exact matEq_symm (matEq_trans (matAdd_congr_matEq act (dual_residual R r sym hn nz))
    (matEq_trans (matAdd_comm _ _ r m) (matAdd_sub_cancel _ _ r m)))

def residualTest (H V E T m k d h N R r i : PTm n) :=
  let W := residual H V R m k r
  lt i N ⋏ inImage E W m d r ⋏ matEq (matMul (entry T i) W h m r) (zeroMat h r) h r

ipra_subst residualTest [subst_residual,subst_inImage,subst_matEq,subst_matMul,subst_entry,
  subst_zeroMat]

theorem residual_extension
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] residualTest H V E T m k d h N R r i)
    (act : Γ ⊢[PRAAx] matEq (matMul A V r m k) (matMul R V r m k) r k) :
    Γ ⊢[PRAAx] agrees (matMul A (metricProjector H V m k) r m m) R
      (constraints H V E T m k d h N) r (N*d) m := by
  have fix := metricProjector_mul_V _ _ _ _ nz
  have same := matEq_trans (matMul_assoc R _ V r m m k) (matMul_congr_right R r m k fix)
  have eq := agrees_of_support sym ok.andE₁ (matEq_symm ok.andE₂.andE₁) ok.andE₂.andE₂
    (matEq_symm same) (matEq_symm (dual_residual R r sym hn nz))
  exact matEq_trans (matMul_congr_left _ r m m (projected_ext H act)) (matEq_symm eq)

#print axioms dual_residual
#print axioms decompose_rows
#print axioms residual_extension

end LeanProofs.IPRA.Analysis.RationalSectionAgreement
