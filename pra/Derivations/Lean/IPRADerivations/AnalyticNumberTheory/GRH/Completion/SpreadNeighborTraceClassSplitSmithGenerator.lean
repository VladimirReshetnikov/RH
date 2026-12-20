import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAdjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithReciprocal

/-! The tower form and its scaled inverse carry the two dual
actions. This step needs no congruence condition on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadOrthogonalProjector (adjoint)
open SpreadNeighborSplitChart (halfRank tower_data)
open SpreadNeighborSplitWeak (width)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTraceFamily (omegaMat omegaBarMat)
open SpreadCodedTowerHenselSeed (towerLatticeInv)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

open SpreadMatrixTrace (subst_same)
open SpreadCodedKroneckerDeterminant (isKron subst_isKron isKron_at kron kron_isKron subst_kron)
open SpreadCodedTraceFamily (kron_block_omega_adjoint)
open SpreadCodedSplitNeighborDeterminant (tower_lattice_self_adjoint)
open SpreadNeighborPullAdjoint (absorb)
open SpreadCodedTowerHenselSeed (point_naturalPoint rightMap_commute_of_self_adjoint)
open SpreadCodedShellBounds (tower_lattice_inverse_pair_exact)

private theorem realize_tensor (h : Γ ⊢[PRAAx] isKron A B G two two N N) :
    Γ ⊢[PRAAx] same A (kron B G two two N N) (two*N) (two*N) := by
  have v := kron_isKron (Γ := Γ) B G two two N N
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,v] using [subst_isKron, subst_kron]
  exact (isKron_at h hi hj).eqTrans (isKron_at v hi hj).eqSymm

theorem tower_action (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let W := halfRank s e
    let N := width s e
    let Y := adjoint (omegaBarMat W) N N
    Γ ⊢[PRAAx] intertwines Y (towerLattice s e) (omegaMat W) N := by
  let W := halfRank s e
  let N := width s e
  let K := towerLattice s e
  have h := tower_data s e hp
  have b := realize_tensor h.andE₁
  have t := kron_block_omega_adjoint h.andE₂.andE₁
  have z : Γ ⊢[PRAAx] intertwines (adjoint (omegaMat W) N N) K (omegaBarMat W) N :=
    sameBit_of_same (chain (pre _ _ b) (chain t (post _ _ (flip b))))
  have v := intertwine_same (flip (tower_lattice_self_adjoint s e)) (intertwine_adjoint z)
  exact sameBit_of_same (chain (same_of_sameBit v) (absorb K (omegaMat W) N N N))

private theorem self_gram {M : PTm n}
    (h : Γ ⊢[PRAAx] same A (SpreadOrthogonalProjector.gram F M N) N N) :
    Γ ⊢[PRAAx] same (adjoint A N N) A N N :=
  chain (SpreadMatrixTrace.star h)
    (chain (SpreadMatrixTrace.reverse_product (adjoint F M N) F N M N)
      (chain (absorb (adjoint F M N) F N M N) (flip h)))

theorem inverse_action (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let W := halfRank s e
    let N := width s e
    let Y := adjoint (omegaBarMat W) N N
    Γ ⊢[PRAAx] intertwines (omegaMat W) (towerLatticeInv s e) Y N := by
  have h := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  ipra_rcases h as ⟨hd,_,a,hs,t,b⟩
  have hA := self_gram t
  exact intertwine_scaled_inverse hd (tower_action s e hp) (canonicalCells_of_integerCells a) b
    (rightMap_commute_of_self_adjoint hA hs (point_naturalPoint _) b)

#print axioms tower_action
#print axioms inverse_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
