import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionInvariant

/-! # Extending a projected operator across excluded sections

An extension R only needs to agree with A on V. Its row space can use
both the target dual VᵀH and rows dual to im E ∩ ker Tⱼ. The latter
need not be orthogonal to V. With the invariance conditions on that
section, R agrees with A P on all admissible inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalSectionAgreement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq subst_matAdd)
open RationalInnerInverse (agrees kernel)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricGram metricProjector_mul_V
  metricProjector_self_adjoint)
open RationalPositiveDefiniteInverse (ratInv symmetric_of_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (dual subst_dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {H V E T m k d h N i A R P B W X r b F L C : PTm n}

/-- The action of A on the columns of V determines A P. -/
theorem projected_ext (H : PTm n) (act : Γ ⊢[PRAAx] matEq (matMul A V r m k)
    (matMul R V r m k) r k) :
    Γ ⊢[PRAAx] matEq (matMul A (metricProjector H V m k) r m m)
      (matMul R (metricProjector H V m k) r m m) r m := by
  let J := ratInv (metricGram H V m k) k
  have move (U : PTm n) := matEq_trans (Γ := Γ)
    (matMul_congr_right U r m m (matMul_assoc (matMul V J m k k) (transpose V m k) H m k m m))
    (matEq_trans (matMul_congr_right U r m m (matMul_assoc V J (dual H V m k) m k k m))
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
  exact matEq_trans (move A) (matEq_trans (matMul_congr_left _ r k m act) (matEq_symm (move R)))

def mixedRows (H V C W m k r : PTm n) :=
  matAdd (matMul C (dual H V m k) r k m) (dual H W m r) r m

ipra_subst mixedRows [subst_matAdd,subst_matMul,subst_dual]

theorem mixed_agrees
    (adj : Γ ⊢[PRAAx] matEq (matMul H P m m m) (matMul (transpose P m m) H m m m) m m)
    (fix : Γ ⊢[PRAAx] matEq (matMul P V m m k) V m k)
    (eq : Γ ⊢[PRAAx] matEq R (mixedRows H V C W m k r) r m)
    (ok : Γ ⊢[PRAAx] agrees (matMul (dual H W m r) P r m m) (dual H W m r) B r b m) :
    Γ ⊢[PRAAx] agrees (matMul R P r m m) R B r b m := by
  let U := matMul C (dual H V m k) r k m
  let D := dual H W m r
  let K := kernel B b m
  have du := matEq_trans (dual_action V k adj) (matMul_congr_left H k m m (transpose_congr_matEq fix))
  have fixed := matEq_trans (matMul_assoc C _ P r k m m) (matMul_congr_right C r k m du)
  have rp := matEq_trans (matMul_congr_left P r m m eq) (matMul_add_left U D P r m m)
  have e := matEq_trans (matMul_congr_left K r m m rp) (matMul_add_left _ _ K r m m)
  have f := matEq_trans (matMul_congr_left K r m m eq) (matMul_add_left _ _ K r m m)
  exact matEq_trans e (matEq_trans (matAdd_congr_matEq (matMul_congr_left K r m m fixed) ok)
    (matEq_symm f))

theorem extension (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (hi : Γ ⊢[PRAAx] lt i N)
    (img : Γ ⊢[PRAAx] matEq (matMul E X m d r) W m r)
    (test : Γ ⊢[PRAAx] matEq (matMul (entry T i) W h m r) (zeroMat h r) h r)
    (image_stable : Γ ⊢[PRAAx] matEq (matMul (metricProjector H V m k) E m m d)
      (matMul E F m d d) m d)
    (kernel_stable : Γ ⊢[PRAAx] matEq (matMul (entry T i) (metricProjector H V m k) h m m)
      (matMul L (entry T i) h h m) h m)
    (eq : Γ ⊢[PRAAx] matEq R (mixedRows H V C W m k r) r m)
    (act : Γ ⊢[PRAAx] matEq (matMul A V r m k) (matMul R V r m k) r k) :
    Γ ⊢[PRAAx] agrees (matMul A (metricProjector H V m k) r m m) R
      (constraints H V E T m k d h N) r (N*d) m := by
  have adj := metricProjector_self_adjoint _ _ _ _ (symmetric_of_matEq_transpose sym) nz
  have fix := metricProjector_mul_V _ _ _ _ nz
  have ok := stable_dual_agrees sym adj fix hi img test image_stable kernel_stable
  exact matEq_trans (matMul_congr_left _ r m m (projected_ext H act)) (mixed_agrees adj fix eq ok)

#print axioms projected_ext
#print axioms mixed_agrees
#print axioms extension

end LeanProofs.IPRA.Analysis.RationalSectionAgreement
