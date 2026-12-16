import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRankSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # The rank cost of a two-sided compression

Apply the right projector term by term. Apply contraction on the
left only after summation. Compute the trace from the selected
independent columns of the projector itself. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Analysis.SchurSum

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalEnergyComparison (transfer_bound)
open RationalIndependentColumns (selectedRank idempotent_trace)
open RationalMatrixAlgebra (matMul matMul_assoc matEq_symm matEq_trans)
open RationalMetricTraceInequalities (hsNormSq orthProjector hsNormSq_left_projector_le
  hsNormSq_congr_matEq schur_projected_sum)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H m L Q Z d r : PTm n}

theorem projected_rank (s : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (rep : Γ ⊢[PRAAx] s.represents H m L Q Z)
    (price : Γ ⊢[PRAAx] le (d*(s.forward*s.reverse*(s.R*selectedRank H Q m m))) (r*s.D)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq H H Z m m)) (natCode r) := by
  unfold represents at rep
  ipra_rcases rep as ⟨pos,iso,cost,eq⟩
  have trace := idempotent_trace H Q m sh ph right.andE₁
  have norm := schur_projected_sum sh ph right trace iso cost
  have factor := matEq_trans (matEq_symm (matMul_assoc L (s.value m) Q m m m m)) eq
  have contraction := hsNormSq_left_projector_le H H L (matMul (s.value m) Q m m m)
    m m sh ph sh ph left
  have bound := rationalLE_congr (hsNormSq_congr_matEq factor) (.eqRefl _) contraction
  exact transfer_bound pos (transitive
    (multiply_monotone _ _ _ (natCode_nonnegative s.D) bound) norm) price

#print axioms projected_rank

end LeanProofs.IPRA.Analysis.SchurSum
