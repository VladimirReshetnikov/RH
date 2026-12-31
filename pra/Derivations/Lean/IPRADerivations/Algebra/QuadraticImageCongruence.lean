import IPRADerivations.Algebra.QuadraticPrincipalImage

/-! # Congruence of a quadratic row product

The two inputs and both weights may change simultaneously. Each
of the four signed dot products only depends on residues modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory
open SignedEuclidean
  (remainder same_remainder_difference same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image_mod (f g r s u v c d : ZB) (a b : ZT n) (K N x y z w : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hf : Γ ⊢[PRAAx] ZB.sameMod f u N x z K) (hg : Γ ⊢[PRAAx] ZB.sameMod g v N x z K)
    (hr : Γ ⊢[PRAAx] ZB.sameMod r c N y w K) (hs : Γ ⊢[PRAAx] ZB.sameMod s d N y w K) :
    let A := image f g r s a b N x y
    let B := image u v c d a b N z w
    Γ ⊢[PRAAx] remainder A.re K ≐ remainder B.re K ⋏ remainder A.im K ≐ remainder B.im K := by
  let gap := fun (i j k l : ZB) =>
    SignedEuclidean.quotient (ZB.dot i j N x y) K - SignedEuclidean.quotient (ZB.dot k l N z w) K
  have p := same_remainder_difference _ _ _ hk (ZB.dot_mod hk hf hr)
  have q := same_remainder_difference _ _ _ hk (ZB.dot_mod hk hg hr)
  have t := same_remainder_difference _ _ _ hk (ZB.dot_mod hk hf hs)
  have e := same_remainder_difference _ _ _ hk (ZB.dot_mod hk hg hs)
  refine .andI (same_residue K _ _ (gap f r u c + a * gap g s v d) hk ?_)
    (same_residue K _ _ (gap g r v c + gap f s u d + b * gap g s v d) hk ?_)
  · ipra_zlc [image,pairDot,QT.add,QT.mul,gap] p + ZT.toZ Γ a * e
  · ipra_zlc [image,pairDot,QT.add,QT.mul,gap] q + t + ZT.toZ Γ b * e

#print axioms image_mod

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
