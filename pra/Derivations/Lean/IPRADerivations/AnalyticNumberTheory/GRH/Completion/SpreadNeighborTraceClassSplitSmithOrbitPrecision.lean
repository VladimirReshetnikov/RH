import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithOrbit

/-! If BF commutes with the generator X, pulling back the second form
GX is the same as pulling back G and multiplying by X. Integral
right multiplication preserves every digit of agreement. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadOrthogonalProjector (adjoint)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedTowerHenselSeed (henselLiftOfApprox henselSeedE henselSeedC)
variable {p m d r V : PTm n}

open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

theorem move_action (G : PTm n) (h : Γ ⊢[PRAAx] intertwines X F X N) :
    Γ ⊢[PRAAx] same (pull (rightMap G X N N N) F N) (rightMap (pull G F N) X N N N) N N := by
  have t := chain (assoc G X F N N N N)
    (chain (pre G N (same_of_sameBit h)) (flip (assoc G F X N N N N)))
  exact chain (pre (adjoint F N N) N t) (flip (assoc _ _ X N N N N))

theorem second_precision (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] matIntegral p X N N)
    (h : Γ ⊢[PRAAx] intertwines X (rightMap B F N N N) X N)
    (v : Γ ⊢[PRAAx] matDivisible p r (matSub (pull (pull G B N) F N) G N N) N N) :
    let H := rightMap G X N N N
    Γ ⊢[PRAAx] matDivisible p r (matSub (pull (pull H B N) F N) H N N) N N := by
  let H := rightMap G X N N N
  have t := chain (flip (compose H B F N)) (chain (move_action G h)
    (post X N (compose G B F N)))
  have u := matDivisible_congr_exp (add_zero r) (matDivisible_rightMap hp v hx)
  exact matDivisible_of_same (chain (matSub_congr t (same_refl _ _ _))
    (flip (rightMap_sub_left _ _ _ _ _ _))) u

#print axioms move_action
#print axioms second_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
