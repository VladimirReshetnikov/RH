import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressedBudget

/-! # One-sided source energy after projection on both sides

Only the original map needs to be close to an isometry. Its restriction
to a source projector followed by target projection obeys the same
upper budget, even when the projected map has a kernel. -/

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
open private hsNormSq_right_projector_trace_eq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

def gramOp (G H A m s : PTm n) :=
  matMul (rectMetricAdjoint G H A m s) A s m s

ipra_subst gramOp [subst_matMul,subst_rectMetricAdjoint]

theorem source_compression (G A m : PTm n) {H Q s : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric H s) (pos : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) :
    Γ ⊢[PRAAx] matEq (gramOp G H (matMul A Q m s s) m s)
      (matMul (matMul Q (gramOp G H A m s) s s s) Q s s s) s s := by
  let D := rectMetricAdjoint G H A m s
  have nz := symmetric_positive_nonzero H s sym pos
  have adj := matEq_trans (rectMetricAdjoint_mul G H H A Q m s s nz)
    (matMul_congr_left D s s m (metricAdjoint_eq_of_self_adjoint H Q s nz hq.andE₂))
  refine matEq_trans (matMul_congr_left _ s m s adj) ?_
  exact matEq_trans (matEq_symm (matMul_assoc (matMul Q D s s m) A Q s m s s))
    (matMul_congr_left Q s s s (matMul_assoc Q D A s s m s))

theorem project_trace (A : PTm n) {G H P C m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (pc : Γ ⊢[PRAAx] orthProjector H C s) :
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul C (gramOp G H (matMul P A m m s) m s) s s s) s)
      (matTrace (matMul C (gramOp G H A m s) s s s) s) := by
  have nz := symmetric_positive_nonzero H s hs hp
  have h := hsNormSq_left_projector_le G H P (matMul A C m s s) m s gs gp hs hp pr
  have eq := hsNormSq_congr_matEq (G₁ := G) (G₂ := H)
    (matMul_assoc (Γ := Γ) P A C m m s s)
  exact rationalLE_congr
    (eq.eqSymm.eqTrans (hsNormSq_right_projector_trace_eq G H _ C m s nz pc))
    (hsNormSq_right_projector_trace_eq G H A C m s nz pc) h

theorem projected_budget {G H P Q A m s b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (hb : Γ ⊢[PRAAx] le one b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b) :
    Γ ⊢[PRAAx] energyBudget H (gramOp G H (matMul P (matMul A Q m s s) m m s) m s) s b := by
  have sa := selfAdjoint_mul_adjoint_left G H A m s gs hs (symmetric_positive_nonzero H s hs hp)
  have major := compressed_budget hs hp sa hq hb near
  have eq := source_compression G A m hs hp hq
  unfold energyBudget atRank
  ipra_enter [hk,pc,tr] with [gs,gp,hs,hp,pr,major,eq] using
    [subst_symmetric,subst_positivePivots,subst_energyBudget,subst_orthProjector,subst_rationalLE,
      subst_matTrace,subst_matMul,subst_natCode,subst_multiply,subst_ap2,subst_gramOp,subst_matEq,
      subst_rectMetricAdjoint]
  have bound := rationalLE_congr (.eqRefl _) (matTrace_congr_matEq (matMul_congr_right _ _ _ _ eq))
    (project_trace _ gs gp hs hp pr pc)
  exact transitive (multiply_monotone _ _ _ (natCode_nonnegative _) bound)
    (energy_at major hk pc tr)

#print axioms projected_budget

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
