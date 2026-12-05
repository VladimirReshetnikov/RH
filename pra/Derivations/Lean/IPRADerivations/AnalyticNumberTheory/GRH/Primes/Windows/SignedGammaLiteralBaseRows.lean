import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralNodeClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaRationalMeshBase
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricRowPayment
import IPRADerivations.Core.BinderTactics

/-!
# Physical approximations to the original signed series bases

Use the original grid denominator and scale at the selected input.
Each literal base is in the unit disk. Its named approximation has a
uniform integer disk cap and the common dyadic error of the mesh clock.
-/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralBaseRows

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (harmonicSlope)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open Products (fact)
open RationalHarmonicInterval (horizon)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaGeometricPowerSeries (nodeBase)
open SignedGammaGeometricRowPayment (baseRows)
open SignedGammaLiteralNodeClock (centerClock compare_at_mesh_clock powerClock)
open SignedGammaNamedExponentialRate (cutoff)
open SignedGammaNamedGeometricCenter (slopeData)
open SignedGammaNamedPhysicalNode (exponentData sampleData sampleF)
open GaussianGammaFiniteApproximantName (exponentialInputData)
open SignedGammaRationalMeshBase (literal_node_ratio nodeDenominator nodeNumerator node_ratio)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_node_comparison (grid : Grid) (x Q l L r i : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i (succ (scalarAt grid.order x)))
    (hsmall : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) Q) :
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let N := succ (scalarAt grid.order x)
    let M := pw a (num 3)
    let A := harmonicSlope a S (mesh l) L
    let c := clock S a Q N r
    let p := c+powerClock A N r
    let y := c+centerClock S M Q N r
    let t := qadd (radiusPoint one M) (radiusPoint i Q)
    let u := multiplier A (fact L) Q (cutoff A p)
    let z := nodeBase grid (pairT x u) i
    let w := ap2 sampleF y (sampleData S M t)
    (Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L) →
    (Γ ⊢[PRAAx] le c l) →
    (Γ ⊢[PRAAx] bounded z (num 4) one ⋏ bounded w (num 4) one ⋏
      distanceBounded z w (num 3) (unit r)) := by
  intro S a N M A c p y t u z w hL hl
  let k := cutoff A p
  let U := nodeNumerator S A (fact L) Q k i
  let V := nodeDenominator S A (fact L) Q k i
  have hF := factorial_positive (Γ := Γ) L
  have ratio := node_ratio S A (fact L) Q k i hS hF hQ
  have zRatio := literal_node_ratio grid x A (fact L) Q k i hS hF hQ
  have hV : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt ratio.andE₂.andE₁)
  have compare : Γ ⊢[PRAAx] distanceBounded z w (num 3) (unit r) :=
    distance_congr (ratio.andE₂.andE₂.eqTrans zRatio.andE₂.andE₂.eqSymm) (.eqRefl _)
      (.eqRefl _) (.eqRefl _) (compare_at_mesh_clock S a Q N l L r i hS ha hQ hi hsmall hL hl)
  have radius : Γ ⊢[PRAAx] bounded (radiusPoint U V) one one :=
    bounded_radius_mono _ _ _ _ _ hV (le_refl one)
      (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm (le_of_lt ratio.andE₂.andE₁))
      (radius_bounded U V hV)
  have hz : Γ ⊢[PRAAx] bounded z one one :=
    bound_congr zRatio.andE₂.andE₂.eqSymm (.eqRefl _) (.eqRefl _) radius
  have near : Γ ⊢[PRAAx] distanceBounded w z (num 3) one :=
    distance_radius_mono_den (le_refl one) (unit_positive r)
      (distance_symmetric z w (num 3) (unit r) (unit_positive r) compare)
  have hw : Γ ⊢[PRAAx] bounded w (num 4) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same (le_refl one) near hz)
  have radiusFour : Γ ⊢[PRAAx] le one (num 4) := le_of_eq_add (d := num 3) (by ipra_ring)
  exact .andI (bounded_radius_mono_one radiusFour hz) (.andI hw compare)


/-- The original rate parameter used by the entire physical mesh. -/
def meshRate (S a Q N l L r : PTm n) : PTm n :=
  let A := harmonicSlope a S (mesh l) L
  let p := clock S a Q N r+powerClock A N r
  multiplier A (fact L) Q (cutoff A p)

def physicalClock (S a Q N r : PTm n) : PTm n :=
  clock S a Q N r+centerClock S (pw a (num 3)) Q N r

private def nodeSchema : PTm 5 :=
  ap2 sampleF (var 4)
    (sampleData (var 1) (var 2) (qadd (radiusPoint one (var 2)) (radiusPoint (var 0) (var 3))))

def physicalBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) nodeSchema

def physicalData (S a Q N r : PTm n) : PTm n :=
  pairVector 3 ![S,pw a (num 3),Q,physicalClock S a Q N r]

theorem physical_body_at (S a Q N r i : PTm n) :
    Γ ⊢[PRAAx] inst2 physicalBody i (physicalData S a Q N r) ≐
      ap2 sampleF (physicalClock S a Q N r)
        (sampleData S (pw a (num 3)) (qadd (radiusPoint one (pw a (num 3))) (radiusPoint i Q))) := by
  have read := subst_pairVector_eq (Γ := Γ) nodeSchema i ![S,pw a (num 3),Q,physicalClock S a Q N r]
  change Γ ⊢[PRAAx] inst2 physicalBody i (physicalData S a Q N r) ≐
    Syn.subst ![i,S,pw a (num 3),Q,physicalClock S a Q N r] nodeSchema at read
  simpa [nodeSchema,sampleData,exponentData,exponentialInputData,slopeData] using read

private theorem subst_clock {m : ℕ} (σ : Fin n → PTm m) (S a Q N r : PTm n) :
    Syn.subst σ (clock S a Q N r) =
      clock (Syn.subst σ S) (Syn.subst σ a) (Syn.subst σ Q) (Syn.subst σ N) (Syn.subst σ r) := by
  have eq (F : PR 2) :
      Syn.subst σ (ap2 F N (pairVector 3 ![S,a,Q,r])) =
        ap2 F (Syn.subst σ N)
          (pairVector 3 ![Syn.subst σ S,Syn.subst σ a,Syn.subst σ Q,Syn.subst σ r]) := by
    simp [pairVector]
  exact eq _

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [Grid.scalarAt,Syn.subst_subst]

ipra_subst mesh [GammaEulerConstantName.mesh,GaussianHarmonicLogarithmName.clock]
ipra_subst harmonicSlope [LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S]
ipra_subst cutoff [GaussianPositiveRationalExponentialDecay.inverseQuery]
ipra_subst multiplier [SignedGammaExponentialRateStep.input]
ipra_subst meshRate [subst_clock]
ipra_subst physicalClock [subst_clock]
ipra_subst physicalData [pairVector]

/-- The actual earliest common precision choices provide the complete
base family expected by the signed-series row comparison. -/
theorem grid_base_rows (grid : Grid) (x Q l L r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hsmall : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) Q) :
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let N := succ (scalarAt grid.order x)
    (Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L) →
    (Γ ⊢[PRAAx] le (clock S a Q N r) l) →
    (Γ ⊢[PRAAx] baseRows grid physicalBody (pairT x (meshRate S a Q N l L r))
      (physicalData S a Q N r) (num 4) (num 3) (unit r)) := by
  intro S a N hL hl
  ipra_enter [index] with [hS,ha,hQ,hsmall,hL,hl] using
    [baseRows,S,a,N,subst_scalarAt,subst_clock,subst_mesh,subst_meshRate,subst_physicalData]
  let j : PTm (n+1) := var 0
  let x' := Syn.shift x
  let Q' := Syn.shift Q
  let l' := Syn.shift l
  let L' := Syn.shift L
  let r' := Syn.shift r
  let S' := scalarAt grid.denominator x'
  let a' := scalarAt grid.scale x'
  let N' := succ (scalarAt grid.order x')
  let z := pairT x' (meshRate S' a' Q' N' l' L' r')
  let Δ := lt j (SignedGammaGeometricRowPayment.nodeCount grid z)::Γ.map Fm.shift
  have indexRead : Δ ⊢[PRAAx] SignedGammaGeometricRowPayment.nodeCount grid z ≐ N' :=
    congrSucc (Prf.eqCongr grid.order (fun _ => fst_pair x' _))
  have hj : Δ ⊢[PRAAx] lt j N' := le_congr (.eqRefl _) indexRead index
  have compared := grid_node_comparison grid x' Q' l' L' r' j hS ha hQ hj hsmall hL hl
  have read := physical_body_at (Γ := Δ) S' a' Q' N' r' j
  exact .andI compared.andE₁
    (.andI (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) compared.andE₂.andE₁)
      (distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) compared.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralBaseRows
