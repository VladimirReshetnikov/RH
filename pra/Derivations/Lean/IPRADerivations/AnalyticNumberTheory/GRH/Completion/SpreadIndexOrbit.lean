import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasis

/-! # Selection from orbit estimates and the common prime tests

The two projected moments use the normalized map. The greedy algorithm
uses its unnormalized columns. The numerical bounds need only that the
source basis spans. A further comparison of metrics gives a column bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (base baseLogNum baseLogDen)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalCyclicAction (bound retained spanning_factor product)
open RationalBlockProjection (rotation_laws)
open RationalGreedySubspaceSelection (greedy199Param greedyRank translateBlockBody)
open RootFreeGreedyRank (greedyStepCount199)
open RationalGaussianEmbedding (scalarZero)
open RationalIndependentColumns (isometries measuredMetric measured_scaled inside_right_mul)
open RationalLocalClearing (allBudgets_at)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_refl matMul)
open RationalMatrixTraceAndProjectors (metricGram matTrace)
open RationalMetricTraceInequalities (orthProjector)
open RationalProjectedEnergy (leftAction preserves ProjectionData OrbitTests projected_inside)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadColumnBasis (scalarMoves scalarBasis sumWidth sumMetric degreeRoom scalar_laws)
open SpreadRamifiedOrbit (selectionResult tested_pool selectionRanks ranked_direct)
open Primes (prime)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)

/-- Tests for the normalized map and the finite translation action.
The scalar rotations and all measurement data are handled separately. -/
def orbitInputs (S : Inputs) (n t : PTm 1) (U p q : PTm 2)
    (D D' : ProjectionData 1) (O : OrbitTests 1)
    (G H E F Z ρ N m s v y w : PTm 1) :=
  let b := base S n t
  let A := scaleMat ρ Z m s
  let P := matMul E F m m m
  symmetric H s ⋏ positivePivots H s ⋏ orthProjector G P m ⋏ (matTrace P m ≐ natCode v) ⋏
  isometries U G N m y ⋏ preserves U P N m y ⋏ leftAction U p q N m y w ⋏
  D.estimates U G H E A m s b N y ⋏ D'.estimates U G H F A m s b N y ⋏
  D.reference U G H A m s y ⋏ O.check U q G H A N m s v b y w

theorem ranks_of_orbit (U p q : PTm 2) (D D' : ProjectionData 1) (O : OrbitTests 1)
    (G H E F Z ρ N m s v y w R L : PTm 1)
    {I : Index 1} {a : PrimeData 2} {shape rows c Y X k f b z B h degree W : PTm 1}
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hM : Γ ⊢[PRAAx] le one M) (width : Γ ⊢[PRAAx] le one s)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (orbit : Γ ⊢[PRAAx] orbitInputs S n t U p q D D' O G H E F Z ρ N m s v y w)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape rows c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom shape rows c k f b h degree W)
    (tests : Γ ⊢[PRAAx] everyPrime I U shape rows c Y X k f b z B R L m N y (matMul E F m m m) Z s a) :
    let T := scalarMoves shape rows c z f B
    let Y₀ := pool shape rows c Y X k f z B (matMul E F m m m) Z m s
    let x := greedy199Param G zero Y₀ m s y
    let j := greedyStepCount199 v (retained H T s f) (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x j
    Γ ⊢[PRAAx] selectionRanks S n t M r v j s := by
  intro T Y₀ x j r
  dsimp only [orbitInputs] at orbit
  ipra_rcases orbit as ⟨hs,hpiv,pr,tr,iso,comm,act,first,second,ref,check⟩
  have laws := rotation_laws z f B _ dim
  ipra_rcases laws as ⟨e,per,trace⟩
  let P := matMul E F m m m
  let V := scalarBasis shape rows c Y X k f z B
  have span := (source_basis dim room tests).andE₂.andE₁
  have sub := inside_right_mul V s (projected_inside U (matMul Z (product T s f) m s s) s pr comm)
  have factor := spanning_factor P hs hpiv (Common.one_le_succ z) e per
    (matEq_refl (scaleMat ρ Z m s) m s) span
  have hb := (SpreadRamifiedOrbit.numerical_bounds S n t sources.andE₁ sources.andE₂ large).andE₁
  have near := ProjectionData.near gs hs hpiv first ref
  have orbitBound := OrbitTests.bound gs gp hs hpiv hN iso act (by ipra_le! with [hb]) near check
  have sel := ranked_direct S n t M U p q D D' G H E F (scaleMat ρ Z m s) T N m s v y w z f Y₀ _ s
    sources.andE₁ sources.andE₂ large hM width hf level gs gp hs hpiv pr tr hN iso comm act e per
    trace first second ref orbitBound sub factor
  ipra_rcases sel as ⟨frac,taken,pos,fit,_⟩
  exact .andI frac (.andI taken (.andI pos fit))

theorem selection_of_orbit (U p q : PTm 2) (D D' : ProjectionData 1) (O : OrbitTests 1)
    (G H E F Z ρ N m s v y w R L ℓ u : PTm 1)
    {I : Index 1} {a : PrimeData 2} {shape rows c Y X k f b z B h degree W : PTm 1}
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hM : Γ ⊢[PRAAx] le one M) (width : Γ ⊢[PRAAx] le one s)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (orbit : Γ ⊢[PRAAx] orbitInputs S n t U p q D D' O G H E F Z ρ N m s v y w)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape rows c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom shape rows c k f b h degree W)
    (form : Γ ⊢[PRAAx] matEq (sumMetric shape rows c (pw (succ z) f * B)) (metricGram G Z m s) s s)
    (tests : Γ ⊢[PRAAx] everyPrime I U shape rows c Y X k f b z B R L m N y (matMul E F m m m) Z s a)
    (hp : Γ ⊢[PRAAx] prime ℓ) (pos : Γ ⊢[PRAAx] rationalLE scalarZero u) :
    let T := scalarMoves shape rows c z f B
    let Y₀ := pool shape rows c Y X k f z B (matMul E F m m m) Z m s
    let J := measuredMetric (scaleMat u G m m) R L m
    let α := multiply u (bound (natCode W) f)
    let β := Syn.subst (Syn.inst ℓ) (price I f s)
    Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L α β Y₀ s := by
  intro T Y₀ J α β
  dsimp only [orbitInputs] at orbit
  ipra_rcases orbit as ⟨hs,hpiv,pr,tr,iso,comm,act,first,second,ref,check⟩
  have laws := scalar_laws dim (.eqRefl T) form
  ipra_rcases laws as ⟨e,per,trace,inv⟩
  have common := common_basis dim room tests form
  have cost := allBudgets_at hp (all_budgets G dim room tests)
  exact tested_pool S n t M U p q D D' O G H E F (scaleMat ρ Z m s) T N m s v y w z f ℓ J R L β s
    sources.andE₁ sources.andE₂ large hM width hf level gs gp hs hpiv pr tr hN iso comm act
    e per trace first second ref check Z ρ (scalarBasis shape rows c Y X k f z B) (natCode W) u
    (matEq_refl _ _ _) common.andE₂.andE₁ common.andE₂.andE₂ inv (measured_scaled u G common.andE₁)
    pos hp cost

#print axioms ranks_of_orbit
#print axioms selection_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
