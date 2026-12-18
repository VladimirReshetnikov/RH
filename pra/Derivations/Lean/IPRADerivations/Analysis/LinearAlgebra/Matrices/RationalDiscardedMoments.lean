import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolutionError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslationRule

/-! # A single projection matrix for the trace and convolution bounds

The coefficients in a row of M are tested against the model trace.
M also acts on the restricted error family indexed by the same set.
The first J indices label the subgroup on which translated copies are
available. Coefficients outside the chosen factor may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (orthProjector rectMetricAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalSignedPairing (invariant squares mean meanData)
open RationalMatrixAverages (weighted defectBody defectData)
open RationalMatrixFamilies (equivariant mass defect_bound)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem discarded_of_moments (c U B : PTm 2) {p q X l r V F R : PTm 2}
    {G H P A m s b N w x y M i K z J t a v α : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hb : Γ ⊢[PRAAx] le one b)
    (sum : Γ ⊢[PRAAx] matEq (matSub (identityMat m) P m m) (weighted c U N w x m) m m)
    (hi : Γ ⊢[PRAAx] lt i N) (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (row : Γ ⊢[PRAAx] isRow c M N i w)
    (small : Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 c i w)) (natCode one))
    (hK : Γ ⊢[PRAAx] le one K) (inv : Γ ⊢[PRAAx] invariant p q c N K w z)
    (chars : Γ ⊢[PRAAx] rationalLE (squares (mean p (character B)) N (meanData K z (pairT y s)))
      (natCode (two*(s*s))))
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (eq : Γ ⊢[PRAAx] equivariant X (defectBody U B) c l r V F M H s N J t
      (defectData (rectMetricAdjoint G H A m s) A s m x y) w a v α)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 12))) (mass X H H s N t))
      (natCode (J*s))) :
    Γ ⊢[PRAAx] discardedBound G H P A m s (pw b (num 4)) (two*s) :=
  discarded_of_invariant c U B gs gp hs hp pr hb sum hi sym idem row small hK inv chars
    (defect_bound hs hp sym idem pos hj eq bound)

#print axioms discarded_of_moments

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
