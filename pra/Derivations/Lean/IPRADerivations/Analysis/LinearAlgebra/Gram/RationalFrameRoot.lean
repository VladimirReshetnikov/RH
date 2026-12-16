import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegerRoot
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealRestriction

/-! # The integer term from the coupled determinant

Compute the root from the rational matrix. The star-fixed
difference has square norm, so clearing the denominator of its
rational square root shows that this integer root is exact. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalCoupled (fixedBasis fixed_norm star_fixed integer_root)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algNorm)
open RationalSupMetric (denominatorOf)
open RationalTrailingMinor (full previous)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N t M f J L R i : PTm n}

def coupledDet (s : TracePair n) (h N M t : PTm n) :=
  let b := (t+one)*h
  determinant (s.coupledFrame h N M t) (b+b)

def frameRoot (s : TracePair n) (h N M t : PTm n) :=
  isqrt (magnitude (s.coupledDet h N M t))

theorem integral_norm (s : TracePair n) {x : PTm n}
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (basis : Γ ⊢[PRAAx] fixedBasis s.E s.C h f J L R i)
    (eq : Γ ⊢[PRAAx] rationalEq x (algNorm s.E h (s.solvedDifference h N M t)))
    (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h (s.solvedDifference h N M t)))
      (natCode (pw (isqrt (magnitude x)) two)) := by
  have star := reg.andE₂.andE₁
  have fixed := star_fixed star (full s.a M t h) (previous s.E s.a M t h) N
  have sq := rationalEq_trans eq (fixed_norm star basis fixed.andE₁)
  exact rationalEq_trans (abs_congr (rationalEq_symm eq)) (integer_root den sq)

theorem frame_root (s : TracePair n)
    (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (basis : Γ ⊢[PRAAx] fixedBasis s.E s.C h f J L R i)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a (t+one) (t+one) h M)
    (inv : Γ ⊢[PRAAx] nonzero (determinant M ((t+one)*h)))
    (den : Γ ⊢[PRAAx] denominatorOf (s.coupledDet h N M t) ≐ one) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h (s.solvedDifference h N M t)))
      (natCode (pw (s.frameRoot h N M t) two)) := by
  exact s.integral_norm reg basis
    (s.coupled_norm N reg.andE₁ reg.andE₂.andE₁ reg.andE₂.andE₂.andE₁ hh hm inv) den

#print axioms frame_root

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
