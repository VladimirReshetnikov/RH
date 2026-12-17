import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalCap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicImageCaps

/-! Charge for cyclic differences before orthogonal projection. The
generators need preserve only the metric pulled back by the original
map. Projecting, translating and then applying a scaled isometry do
not require any new estimates on individual translates. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (columnCap subst_columnCap cap_congr cap_metric_congr imageCaps
  column_cap_mul isometries subst_isometries isometry_at orthogonal_cap scaled_cap)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody
  inst2_translateBlockBody)
open RationalLocalInversion (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U : PTm 2} {G J R P Z T W X L N m s k f y a u : PTm n}

theorem projected_product_cap
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (e : Γ ⊢[PRAAx] commuting T s f)
    (inv : Γ ⊢[PRAAx] invariantFamily G Z T m s f)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram G Z m s) W s k a) :
    Γ ⊢[PRAAx] columnCap G (matMul (candidates P Z T m s f) W m s k) m k (bound a f) := by
  have eq := matEq_trans (Γ := Γ) (matMul_assoc P (matMul Z (product T s f) m s s) W m m s k)
    (matMul_congr_right P m m k (matMul_assoc Z (product T s f) W m s s k))
  exact cap_congr (matEq_symm eq) (orthogonal_cap gs gp pr (product_column_bound gs gp e inv cap))

theorem measured_isometries (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (sim : Γ ⊢[PRAAx] matEq (metricGram J R L m) (scaleMat u G m m) m m)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (cap : Γ ⊢[PRAAx] columnCap G X m k a) :
    Γ ⊢[PRAAx] imageCaps (translateBlockBody U) J R L N m k
      (greedy199Param G zero X m k y) (multiply u a) := by
  unfold imageCaps
  ipra_enter [hg] with [iso,sim,pos,cap] using [subst_isometries,subst_matEq,subst_metricGram,
    subst_scaleMat,subst_rationalLE,subst_scalarZero,subst_columnCap,subst_matMul,
    subst_inst2,subst_greedy199Param,subst_multiply]
  ipra_rw [inst2_translateBlockBody] using [subst_columnCap,subst_matMul]
  have motion := isometry_at iso hg
  exact scaled_cap _ _ _ _ _ _ _ _ _ sim pos
    (column_cap_mul (cap_metric_congr (matEq_symm motion) cap))

#print axioms projected_product_cap
#print axioms measured_isometries

end LeanProofs.IPRA.Analysis.RationalCyclicAction
