import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedEnergy

/-! # The energy of a map into a low-dimensional target

Test the source budget on the orthogonal complement of the kernel.
Its dimension is at most the trace of any target projector fixing the
map, even for a redundant set of columns. -/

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

open RationalGreedySubspaceSelection (source_kernel_complement_projector projector_complement_rank)
open RationalIndependentColumns (fixes_selected selected_projector)
open RationalOrthogonalBasis (matEq_zero_cols positivePivots_zero metricProjector_zero_cols
  absorbCols_kernel_complement)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matSub_zero_right)
open RationalDivision (rationalEq_of_eq)
open RationalArgmin (eq_le)
open GaussianRationalSyntheticBounds (natCode_order)

theorem target_energy_bound {G H P X m s v b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (fix : Γ ⊢[PRAAx] matEq (matMul P X m m s) X m s)
    (budget : Γ ⊢[PRAAx] energyBudget H (gramOp G H X m s) s b) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 6)))
      (RationalMetricTraceInequalities.hsNormSq G H X m s)) (natCode (pw b (num 6)*v+s)) := by
  have sel := selected_projector G X m s gs gp
  have size := projector_complement_rank G P _ v _ m gs gp pr sel.andE₁
    (fixes_selected G P X m s gs gp fix) (rationalEq_of_eq tr) (rationalEq_of_eq sel.andE₂.andE₁)
  have data := absorbCols_kernel_complement G zero X m zero s gs gp (positivePivots_zero _)
  have gain := le_congr (data.andE₂.andE₂.andE₁.eqTrans (zero_add _)) (.eqRefl _)
    size.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have src := source_kernel_complement_projector G H P zero X m zero s gs gp hs hp
    (positivePivots_zero _) pr (matEq_zero_cols _ _ m) fix
  dsimp only at src
  ipra_rcases src as ⟨pc,tc,small,leS,keep⟩
  have leV := le_trans small gain
  have h := energy_at budget leS pc (eq_le (rationalEq_of_eq tc))
  have drop := matEq_trans (Γ := Γ) (matSub_congr_matEq (matEq_refl P m m)
    (metricProjector_zero_cols G zero m)) (matSub_zero_right P m m)
  have eq := matEq_trans (matMul_congr_left X m m s drop) fix
  have restore := matEq_trans (matMul_congr_left _ m s s (matEq_symm eq)) (matEq_trans keep eq)
  have nz := symmetric_positive_nonzero H s hs hp
  have price := (hsNormSq_right_projector_trace_eq G H X _ m s nz pc).eqSymm.eqTrans
    (hsNormSq_congr_matEq restore)
  exact transitive (rationalLE_congr (RationalAlgebra.multiply_congr (.eqRefl _) price) (.eqRefl _) h)
    (natCode_order _ _ (add_le_add_right s (mul_le_mul_left _ leV)))

#print axioms target_energy_bound

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
