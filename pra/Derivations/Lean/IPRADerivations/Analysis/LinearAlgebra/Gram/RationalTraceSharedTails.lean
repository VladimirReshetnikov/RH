import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedTailReversal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameRows

/-! # Two image tests for the standard trace plane

Test the standard tail against the other frame and the other final
block against the standard frame. The standard dual and the leading
minor then give the missing tail in the other direction. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBorderedColumns (minorBlock)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (tailTest solvable shared)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g u s h j k : PTm n}

def sharedTests (B F d j k h : PTm n) :=
  tailTest F B d j k ⋏ solvable B F d (j+k) h (j+k+h)

theorem share_of_inclusions (P N B : PTm n)
    (pos : Γ ⊢[PRAAx] le one g)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) :
    let w := j+k
    let d := u*h
    let F := inclusions (g*h) h w
    let x := rows (middleChange P N (monus g one*h) h) (g*h) h w
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock (x.products B N h w d) j k h) j)) →
    (Γ ⊢[PRAAx] sharedTests B F d j k h) →
    (Γ ⊢[PRAAx] shared B F d j k h) := by
  intro w d F x lead tests
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have part : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have size : Γ ⊢[PRAAx] u*h ≐ g*h+h+(j+k+(j+k)) := by ipra_rw [dim,width]; ipra_ring
  have fr := inclusion_frame P N part size
  have dual := inclusion_dual (middleChange P N (monus g one*h) h) size
  exact .andI (x.reverse_shared N fr dual lead tests.andE₁) tests

#print axioms share_of_inclusions

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
