import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Extending an action by the identity on a complementary summand

For an idempotent F, the matrix I − F + RF acts as R on the image of F
and fixes the kernel. The multiplication law only needs the right factor
to commute with F. The ambient dimension stays the same for every power. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_comm)
open RationalDivision (subtract subtract_congr)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat matEq_scaleMat_reciprocal)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_eq_of_add matTrace
  matTrace_congr_matEq matTrace_add matTrace_sub matTrace_id)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S F M d c : PTm n}

def mask (R F d : PTm n) : PTm n :=
  matAdd (matSub (identityMat d) F d d) (matMul R F d d d) d d

ipra_subst mask [subst_matAdd, subst_matSub, subst_identityMat, subst_matMul]

theorem mask_congr (F : PTm n) (h : Γ ⊢[PRAAx] matEq R S d d) :
    Γ ⊢[PRAAx] matEq (mask R F d) (mask S F d) d d :=
  matAdd_congr_matEq (matEq_refl (matSub (identityMat d) F d d) d d) (matMul_congr_left F d d d h)

theorem mask_id (F d : PTm n) :
    Γ ⊢[PRAAx] matEq (mask (identityMat d) F d) (identityMat d) d d := by
  unfold mask
  ipra_mat_expr

theorem mask_mul (R : PTm n) (hF : Γ ⊢[PRAAx] idempotent F d)
    (fs : Γ ⊢[PRAAx] commutes F S d) :
    Γ ⊢[PRAAx] matEq (matMul (mask R F d) (mask S F d) d d d)
      (mask (matMul R S d d d) F d) d d := by
  unfold mask
  unfold idempotent at hF
  unfold commutes at fs
  ipra_mat_expr [fs, hF]

theorem power_mask (i : PTm n) (hF : Γ ⊢[PRAAx] idempotent F d)
    (fr : Γ ⊢[PRAAx] commutes F R d) :
    Γ ⊢[PRAAx] matEq (power (mask R F d) d i) (mask (power R d i) F d) d d := by
  ipra_binduct i using [subst_matEq, subst_power, subst_mask]
  · ipra_rw* [power_zero] using [subst_matEq, subst_mask]
    exact matEq_symm (mask_id _ _)
  · ipra_step [ih] with [hF,fr] using [subst_matEq, subst_power, subst_mask,
      subst_idempotent, subst_commutes]
    ipra_rw* [power_succ] using [subst_matEq, subst_mask]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (mask_mul _ hF (commute_power _ fr))

theorem trace_mask (R F d : PTm n) :
    Γ ⊢[PRAAx] matTrace (mask R F d) d ≐
      add (subtract (natCode d) (matTrace F d)) (matTrace (matMul R F d d d) d) :=
  (matTrace_add (matSub (identityMat d) F d d) (matMul R F d d d) d).eqTrans (add_congr
    ((matTrace_sub (identityMat d) F d).eqTrans (subtract_congr (matTrace_id d) (.eqRefl _)))
    (.eqRefl _))

theorem trace_power_mask (i : PTm n) (hF : Γ ⊢[PRAAx] idempotent F d)
    (fr : Γ ⊢[PRAAx] commutes F R d) :
    Γ ⊢[PRAAx] matTrace (power (mask R F d) d i) d ≐
      add (subtract (natCode d) (matTrace F d)) (projectedTrace R F d i) :=
  (matTrace_congr_matEq (power_mask i hF fr)).eqTrans (trace_mask _ _ _)

theorem mask_shift (c M F d : PTm n) :
    Γ ⊢[PRAAx] matEq (mask (matAdd (identityMat d) (scaleMat c M d d) d d) F d)
      (matAdd (identityMat d) (scaleMat c (matMul M F d d d) d d) d d) d d := by
  unfold mask
  ipra_mat_expr

theorem mask_mul_shift (hF : Γ ⊢[PRAAx] idempotent F d) (fs : Γ ⊢[PRAAx] commutes F S d)
    (rs : Γ ⊢[PRAAx] matEq (matMul R S d d d)
      (matAdd (identityMat d) (scaleMat c M d d) d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul (mask R F d) (mask S F d) d d d)
      (matAdd (identityMat d) (scaleMat c (matMul M F d d d) d d) d d) d d :=
  ipra_chain matEq_trans [mask_mul R hF fs, mask_congr F rs, mask_shift c M F d]

/-- Recover commutation with M from commutation with a nontrivial shift I + cM. -/
theorem commute_of_shift (hc : Γ ⊢[PRAAx] nonzero c)
    (fr : Γ ⊢[PRAAx] commutes F R d)
    (e : Γ ⊢[PRAAx] matEq R (matAdd (identityMat d) (scaleMat c M d d) d d) d d) :
    Γ ⊢[PRAAx] commutes M F d := by
  have hm := matEq_scaleMat_reciprocal hc (matEq_symm
    (matSub_eq_of_add (matEq_trans e (matAdd_comm _ _ _ _)) (matEq_refl (identityMat d) d d)))
  unfold commutes at fr ⊢
  refine matEq_trans (matMul_congr_left F d d d hm)
    (matEq_trans ?_ (matEq_symm (matMul_congr_right F d d d hm)))
  ipra_mat_expr [fr]

#print axioms mask_mul
#print axioms power_mask
#print axioms trace_power_mask
#print axioms mask_mul_shift
#print axioms commute_of_shift

end LeanProofs.IPRA.Analysis.RationalCyclicAction
