import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFrameSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullbackAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionOnto

/-! # Orthogonal projections onto invariant column spans

Test the map and its adjoint on generators of the two spans.
Each test extends to every linear combination, including the
columns of the computed projection. Taking the adjoint of the
second identity then identifies both products with the same
compression. The generators may be dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Analysis.GaussianProjectionCommute

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open SpreadMatrixTrace (same assoc chain flip post pre reverse_product star)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint)
open SpreadProjectionPairing (of_onto)
open SpreadProjectorSize (onto)
open SpreadSplit.RegularFrame (combinations replace_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A B C L M N K : PTm n}

theorem extend (X k : PTm n)
    (h : Γ ⊢[PRAAx] same (rightMap P (rightMap A B M L N) M M N) (rightMap A B M L N) M N) :
    let D := rightMap B X L N k
    Γ ⊢[PRAAx] same (rightMap P (rightMap A D M L k) M M k) (rightMap A D M L k) M k :=
  replace_columns _ _ _ _ _ (flip (assoc A B X M L N k)) (combinations _ _ _ _ _ _ h)

/-- Pass first to the pivot frame, then to the projection built from that frame. -/
theorem image
    (h : Γ ⊢[PRAAx] same (rightMap P (rightMap A B M L N) M M N) (rightMap A B M L N) M N) :
    let Q := onto B L N
    Γ ⊢[PRAAx] same (rightMap P (rightMap A Q M L L) M M L) (rightMap A Q M L L) M L :=
  extend _ _ (extend _ _ h)

theorem intertwine (hb : Γ ⊢[PRAAx] shape B L N) (hc : Γ ⊢[PRAAx] shape C M K)
    (ha : Γ ⊢[PRAAx] same (rightMap (onto C M K) (rightMap A B M L N) M M N)
      (rightMap A B M L N) M N)
    (hadj : Γ ⊢[PRAAx] same (rightMap (onto B L N) (rightMap (adjoint A M L) C L M K) L L K)
      (rightMap (adjoint A M L) C L M K) L K) :
    Γ ⊢[PRAAx] same (rightMap (onto C M K) A M M L) (rightMap A (onto B L N) M L L) M L := by
  let P := onto C M K
  let Q := onto B L N
  let U := rightMap (adjoint A M L) P L M M
  have hp := (of_onto _ _ _ hc).andE₁
  have hq := (of_onto _ _ _ hb).andE₁
  have back : Γ ⊢[PRAAx] same (adjoint U L M) (rightMap P A M M L) M L :=
    chain (reverse_product _ _ _ _ _) (chain (post _ _ hp) (absorb P A M M L))
  have fixed : Γ ⊢[PRAAx] same (rightMap (rightMap P A M M L) Q M L L) (rightMap P A M M L) M L :=
    chain (post Q L (flip back)) (chain (pre _ _ (flip hq))
      (chain (flip (reverse_product Q U L L M)) (chain (star (image hadj)) back)))
  exact chain (flip fixed) (chain (assoc P A Q M M L L) (image ha))

theorem commute (hb : Γ ⊢[PRAAx] shape B M N)
    (ha : Γ ⊢[PRAAx] same (rightMap (onto B M N) (rightMap A B M M N) M M N)
      (rightMap A B M M N) M N)
    (hadj : Γ ⊢[PRAAx] same (rightMap (onto B M N) (rightMap (adjoint A M M) B M M N) M M N)
      (rightMap (adjoint A M M) B M M N) M N) :
    Γ ⊢[PRAAx] same (rightMap (onto B M N) A M M M) (rightMap A (onto B M N) M M M) M M :=
  intertwine hb hb ha hadj

#print axioms extend
#print axioms image
#print axioms intertwine
#print axioms commute

end LeanProofs.IPRA.Analysis.GaussianProjectionCommute
