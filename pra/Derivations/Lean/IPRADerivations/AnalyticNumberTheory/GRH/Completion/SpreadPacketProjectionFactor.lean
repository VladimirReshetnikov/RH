import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRange

/-! Factor the computed projection through the original generators on either side. This reduces comparison of two subspaces to identities on their generating tables. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalPivotRowBasis (pivotRows)
open GaussianRationalFullRowInverse (inverse)
open SpreadMatrixTrace (same chain flip pre post star assoc reverse_product)
open SpreadPivotCoordinates (frame)
open SpreadProjectorSize (onto)
open SpreadOrthogonalProjector (adjoint dual)
open SpreadProjectionPairing (orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (A M N : PTm n) :=
  let k := rank A M N
  rightMap (inverse (pivotRows A M N) k N) (dual (frame A M N) M k) N k M

theorem factor (A M N : PTm n) :
    Γ ⊢[PRAAx] same (onto A M N) (rightMap A (coefficients A M N) M N M) M M :=
  assoc A (inverse (pivotRows A M N) (rank A M N) N) (dual (frame A M N) M (rank A M N))
    M N (rank A M N) M

theorem extend_right (A X Y M N L : PTm n)
    (e : Γ ⊢[PRAAx] same (rightMap X A L M N) (rightMap Y A L M N) L N) :
    Γ ⊢[PRAAx] same (rightMap X (onto A M N) L M M) (rightMap Y (onto A M N) L M M) L M := by
  let C := coefficients A M N
  have r (Z : PTm n) := chain (pre Z L (factor (Γ := Γ) A M N)) (flip (assoc Z A C L M N M))
  exact chain (r X) (chain (post C M e) (flip (r Y)))

theorem extend_left (A X Y M N L : PTm n)
    (o : Γ ⊢[PRAAx] orthogonal (onto A M N) M)
    (e : Γ ⊢[PRAAx] same (rightMap (adjoint A M N) X N M L)
      (rightMap (adjoint A M N) Y N M L) N L) :
    Γ ⊢[PRAAx] same (rightMap (onto A M N) X M M L) (rightMap (onto A M N) Y M M L) M L := by
  let C := coefficients A M N
  have u := chain (flip o.andE₁) (chain (star (factor A M N)) (reverse_product A C M N M))
  have r (Z : PTm n) := chain (post Z L u) (assoc (adjoint C N M) (adjoint A M N) Z M N M L)
  exact chain (r X) (chain (pre (adjoint C N M) M e) (flip (r Y)))

#print axioms factor
#print axioms extend_right
#print axioms extend_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
