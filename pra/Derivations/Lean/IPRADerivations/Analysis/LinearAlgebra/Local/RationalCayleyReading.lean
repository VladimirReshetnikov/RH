import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwiningAt
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyQuotient

/-! # Reading a Cayley transform through a rectangular map

An intertwiner for the parameters also intertwines the transforms.
Where the parameter vanishes after applying W, the transform acts
as the identity after applying W at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalLocalCayley

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (intertwinesAt intertwines_mul intertwines_inverse
  intertwines_plus intertwines_minus modAt of_equal addAt rightAt congrAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k W A B R S P Q m d : PTm n}

theorem transform_intertwinesAt (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] regular p A R P m) (b : Γ ⊢[PRAAx] regular p B S Q d)
    (ab : Γ ⊢[PRAAx] intertwinesAt p k W A B m d) :
    Γ ⊢[PRAAx] intertwinesAt p k W (transform A P m) (transform B Q d) m d :=
  intertwines_mul hp a.andE₂.andE₁.andE₁ b.andE₂.andE₂.andE₂.andE₁
    (intertwines_plus hp ab) (intertwines_inverse hp a.andE₂.andE₂ b.andE₂.andE₂
      (intertwines_minus hp ab))

theorem transform_fixedAt (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] regular p B S Q d)
    (kill : Γ ⊢[PRAAx] modAt p k (matMul W B m d d) (zeroMat m d) m d) :
    Γ ⊢[PRAAx] modAt p k (matMul W (transform B Q d) m d d) W m d := by
  ipra_obtain ⟨_,iq,inv,_⟩ := b.andE₂.andE₂
  have sides : Γ ⊢[PRAAx] modAt p k (matMul W (matAdd (identityMat d) B d d) m d d)
      (matMul W (matSub (identityMat d) B d d) m d d) m d :=
    of_equal hp (by ipra_mat_expr) (addAt hp kill kill)
  unfold transform
  refine congrAt hp (rightAt hp sides iq) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_
  ipra_mat_mul [inv]

#print axioms transform_intertwinesAt
#print axioms transform_fixedAt

end LeanProofs.IPRA.Analysis.RationalLocalCayley
