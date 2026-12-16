import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressedIdentity

/-! # The upper energy bound for a compression

Restoring the complement adds a nonnegative trace against every
orthogonal projector. Apply the near-identity bound to the restored
operator and then drop the complementary term. -/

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

open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq matAdd_assoc matAdd_comm
  matAdd_neg_cancel matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_left matMul_sub_right matTrace_add)
open RationalMetricTraceInequalities (selfAdjoint_sub selfAdjoint_sandwich selfAdjoint_add
  orthProjector_complement trace_sq_compression_le trace_selfAdjoint_sq_mul_sq_nonneg)
open RationalAlgebra (multiply_congr)
open private matMul_congr_matEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

open RationalLocalExceptional (matMul_add_right)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode add_zero_right)
open RationalOrthogonalBasis (rationalLE_of_rationalEq_left)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (reflexive)

theorem trace_add_projector (A : PTm n) {H C P s : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric H s) (pos : Γ ⊢[PRAAx] positivePivots H s)
    (pc : Γ ⊢[PRAAx] orthProjector H C s) (pp : Γ ⊢[PRAAx] orthProjector H P s) :
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul C A s s s) s)
      (matTrace (matMul C (matAdd A P s s) s s s) s) := by
  have nn := trace_selfAdjoint_sq_mul_sq_nonneg H C P s sym pos pc.andE₂ pp.andE₂
  have cp := matTrace_congr_matEq (matMul_congr_matEq pc.andE₁ pp.andE₁)
  have h := add_monotone _ _ _ _ (reflexive (matTrace (matMul C A s s s) s))
    (rationalLE_congr (.eqRefl _) cp nn)
  have eq := (matTrace_congr_matEq (matMul_add_right (Γ := Γ) C A P s s s)).eqTrans
    (matTrace_add _ _ s)
  exact rationalLE_congr (.eqRefl _) eq.eqSymm
    (rationalLE_of_rationalEq_left (rationalEq_trans (rationalEq_of_eq (add_zero_right _))
      (rationalEq_recode _)) h)

theorem compressed_budget {H A Q s b : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric H s) (pos : Γ ⊢[PRAAx] positivePivots H s)
    (sa : Γ ⊢[PRAAx] selfAdjoint H A s) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (hb : Γ ⊢[PRAAx] le one b) (near : Γ ⊢[PRAAx] nearIdentity A s b) :
    Γ ⊢[PRAAx] energyBudget H (matMul (matMul Q A s s s) Q s s s) s b := by
  have comp := orthProjector_complement hq
  have major := budget_of_near sym pos (selfAdjoint_add (selfAdjoint_sandwich sa hq.andE₂) comp.andE₂)
    hb (restored_near sym pos sa hq near)
  unfold energyBudget atRank
  ipra_enter [hk,pr,tr] with [sym,pos,major,comp] using
    [subst_symmetric,subst_positivePivots,subst_energyBudget,subst_orthProjector,subst_rationalLE,
      subst_matTrace,subst_matMul,subst_natCode,subst_multiply,subst_ap2,RationalBlockTriangular.subst_matAdd]
  exact transitive (multiply_monotone _ _ _ (natCode_nonnegative _)
    (trace_add_projector _ sym pos pr comp)) (energy_at major hk pr tr)

#print axioms compressed_budget

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
