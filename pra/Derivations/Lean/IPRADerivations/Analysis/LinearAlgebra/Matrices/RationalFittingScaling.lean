import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedLattice

/-! # The Fitting projector is unchanged by clearing denominators

For two stable matrices differing by a nonzero scalar, each projector
fixes the image of the other and has the same kernel. Their product
equals each of them, even if the two sections were chosen independently. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalStableProjector

open_ipra
open RationalCyclicProduct (power_nat_scale)
open RationalDivision (reciprocal rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq matEq_scaleMat_reciprocal)
open RationalNaturalScaling (nat_nonzero)
open RationalPrimeValuation (nonzero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H J H' J' m c b : PTm n}

theorem projector_scale (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] stable H J m) (h' : Γ ⊢[PRAAx] stable H' J' m)
    (e : Γ ⊢[PRAAx] matEq H' (scaleMat c H m m) m m) :
    Γ ⊢[PRAAx] matEq (projector H' J' m) (projector H J m) m m := by
  let P := projector H J m
  let Q := projector H' J' m
  have rev := matEq_scaleMat_reciprocal hc (matEq_symm e)
  have right := ipra_chain matEq_trans with matEq_symm [
    matMul_congr_right P m m m e,scaleMat_mul_left c P H m m m,
    scaleMat_congr_matEq (rationalEq_refl c) (fixes_right h),← e]
  have left := ipra_chain matEq_trans with matEq_symm [
    matMul_congr_left Q m m m rev,scaleMat_mul_right (reciprocal c) H' Q m m m,
    scaleMat_congr_matEq (rationalEq_refl (reciprocal c)) (fixes_left h'),← rev]
  exact ipra_chain matEq_trans with matEq_symm [
    matMul_assoc H' J' H' m m m m,
    ← matMul_replace_left (matMul J' H' m m m) m right,
    ← matMul_congr_right P m m m (matMul_assoc H' J' H' m m m m),
    matMul_replace_right (matMul H J m m m) m left]

theorem fitting_nat_scale (A m : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] matEq (fitting (scaleMat (natCode b) A m m) m) (fitting A m) m m :=
  projector_scale (nat_nonzero (pw b m) (pw_one_le hb m))
    (fitting_stable A m) (fitting_stable (scaleMat (natCode b) A m m) m) (power_nat_scale b A m m)

#print axioms projector_scale
#print axioms fitting_nat_scale

end LeanProofs.IPRA.Analysis.RationalStableProjector
