import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Weighted Hilbert–Schmidt bounds under two orthogonal projections -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra (matEq matMul)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg)
open RationalSymmetricFactorization (symmetric positivePivots)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {H m P Q A Z D R : PTm n}

theorem projected_bound
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H P m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul P A m m m) Q m m m) Z m m)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H A m m)) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H Z m m)) (natCode R) := by
  have bound := transitive
    (hsNormSq_right_projector_le H H Q (matMul P A m m m) m m sh ph sh ph right)
    (hsNormSq_left_projector_le H H P A m m sh ph sh ph left)
  have cmp := rationalLE_congr (hsNormSq_congr_matEq eq) (.eqRefl _) bound
  exact transitive (rationalLE_mul_nonneg (natCode_nonneg_rat D)
    (hsNormSq_nonneg H H Z m m sh ph sh ph) (reflexive _) cmp) h

#print axioms projected_bound

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
