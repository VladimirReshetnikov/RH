import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasis

/-! # Selection from orbit estimates and the common prime tests

The two projected moments use the normalized map. The greedy algorithm
uses its unnormalized columns. No separate spanning, local cost or
length certificates for that pool are required. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (base)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalCyclicAction (bound)
open RationalGaussianEmbedding (scalarZero)
open RationalIndependentColumns (isometries measuredMetric measured_scaled)
open RationalLocalClearing (allBudgets_at)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_refl matMul)
open RationalMatrixTraceAndProjectors (metricGram matTrace)
open RationalMetricTraceInequalities (orthProjector)
open RationalProjectedEnergy (leftAction preserves ProjectionData OrbitTests)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadColumnBasis (scalarMoves scalarBasis sumWidth sumMetric degreeRoom scalar_laws)
open SpreadRamifiedOrbit (selectionResult tested_pool)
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

#print axioms selection_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
