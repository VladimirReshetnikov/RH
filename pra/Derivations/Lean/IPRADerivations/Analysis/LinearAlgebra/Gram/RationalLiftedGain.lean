import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedSide

/-! # Pair gain from the two lifted sides and a difference of forms -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (nullity selectedRank rank_from_nullity)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O j t e τ σ T M N f : PTm n}
variable {K E F F' d k i : PTm n}

variable {A B R S r s G L W : PTm n}

theorem lifted_gain (x y : Side n) (z w : Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le one k)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j)
    (forward : Γ ⊢[PRAAx] z.valid x y E F F' j t d M σ)
    (back : Γ ⊢[PRAAx] w.valid y x E F' F j t d M τ) :
    let b := two*f*k
    let u := monus k i*f
    let D := x.value y J j t M
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*i) →
    (Γ ⊢[PRAAx] x.lifted P H U V J O b j t e τ T M N f R A r d) →
    (Γ ⊢[PRAAx] y.lifted P H U V J O b j t e σ T M N f S B s d) →
    (Γ ⊢[PRAAx] x.compatible y H U V K b e) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L W d b r s) →
    (Γ ⊢[PRAAx] le one D ⋏ gain D (x.cut.gauge M N f) (y.cut.gauge M N f)
      T (pw M u) (pw two u)) := by
  intro b u D sp pp sh ph hu hv ker left right eq link
  have rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ two*u := by
    refine (rank_from_nullity sp pp (Common.one_le_mul _ _ Common.one_le_two hf) ker).eqTrans ?_
    unfold u
    ipra_ring
  have int := tail_quotient x y w hm ig back rank left right link
  exact pair_gain x y z w hf hk hm hn ij sj pj forward back sp pp sh ph hu hv ker
    left.andE₁ right.andE₁ eq int

#print axioms lifted_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
