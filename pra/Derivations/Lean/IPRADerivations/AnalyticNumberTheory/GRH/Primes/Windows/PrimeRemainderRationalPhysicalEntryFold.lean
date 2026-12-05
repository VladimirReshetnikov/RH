import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryFoldDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralBaseRows

/-! Two independent finite harmonic clocks can feed the same named
physical node and the same original clipped integer prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPhysicalEntryFold

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (harmonicSlope)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalEntryFoldDistance (original_entry_fold_against_common_observation)
open PrimeRemainderRationalFold (entryBody terminalCostBody)
open Products (fact)
open SignedGammaLiteralBaseRows (grid_node_comparison physicalBody physicalData physical_body_at)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff)
open SignedGammaRationalMeshBase (literal_node_ratio nodeDenominator nodeNumerator node_gap_budget)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear the actual physical base using the finite harmonic
approximation selected at l and L. -/
def physicalNumerator (grid : Grid) (x Q l L r i : PTm n) : PTm n :=
  let S := scalarAt grid.denominator x
  let a := scalarAt grid.scale x
  let N := succ (scalarAt grid.order x)
  let A := harmonicSlope a S (mesh l) L
  let p := clock S a Q N r+powerClock A N r
  nodeNumerator S A (fact L) Q (cutoff A p) i

def physicalDenominator (grid : Grid) (x Q l L r i : PTm n) : PTm n :=
  let S := scalarAt grid.denominator x
  let a := scalarAt grid.scale x
  let N := succ (scalarAt grid.order x)
  let A := harmonicSlope a S (mesh l) L
  let p := clock S a Q N r+powerClock A N r
  nodeDenominator S A (fact L) Q (cutoff A p) i

/-- Both the exact rational ratio and its named physical observation
are read at the original node i, with a coarse gap independent of l and L. -/
theorem physical_ratio_at (grid : Grid) (x Q l L r i : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x)) (hQ : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i (succ (scalarAt grid.order x)))
    (hsmall : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) Q) :
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let N := succ (scalarAt grid.order x)
    let U := physicalNumerator grid x Q l L r i
    let V := physicalDenominator grid x Q l L r i
    let w := inst2 physicalBody i (physicalData S a Q N r)
    (Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh l)) L) →
    (Γ ⊢[PRAAx] le (clock S a Q N r) l) →
    (Γ ⊢[PRAAx] le one V ⋏ lt U V ⋏ le V (succ S*monus V U) ⋏
      distanceBounded (radiusPoint U V) w (num 3) (unit r)) := by
  intro S a N U V w hL hl
  let A := harmonicSlope a S (mesh l) L
  let p := clock S a Q N r+powerClock A N r
  let k := cutoff A p
  have hF := factorial_positive (Γ := Γ) L
  have ratio := literal_node_ratio grid x A (fact L) Q k i hS hF hQ
  have hUV : Γ ⊢[PRAAx] lt U V := ratio.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt hUV)
  have gap := node_gap_budget S A (fact L) Q k i hF hQ
  have compare := grid_node_comparison grid x Q l L r i hS ha hQ hi hsmall hL hl
  have near : Γ ⊢[PRAAx] distanceBounded (radiusPoint U V) w (num 3) (unit r) :=
    distance_congr ratio.andE₂.andE₂ (physical_body_at S a Q N r i).eqSymm
      (.eqRefl _) (.eqRefl _) compare.andE₂.andE₂
  exact .andI hV (.andI hUV (.andI gap near))

/-- The complete original entry folds at two independently clocked
rational bases approximate one another through the same physical name.
The supplied scalar bodies read the exact natural numerators and
denominators of the two grid observations. -/
theorem original_entry_fold_same_physical_node (grid : Grid) (horizon U V W Z : PTm 1) (data : SmoothingData)
    (x Q l₀ L₀ l₁ L₁ r i : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x)) (hQ : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i (succ (scalarAt grid.order x)))
    (hsmall : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) Q)
    (hU : Γ ⊢[PRAAx] scalarAt U x ≐ physicalNumerator grid x Q l₀ L₀ r i)
    (hV : Γ ⊢[PRAAx] scalarAt V x ≐ physicalDenominator grid x Q l₀ L₀ r i)
    (hW : Γ ⊢[PRAAx] scalarAt W x ≐ physicalNumerator grid x Q l₁ L₁ r i)
    (hZ : Γ ⊢[PRAAx] scalarAt Z x ≐ physicalDenominator grid x Q l₁ L₁ r i) :
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let N := succ (scalarAt grid.order x)
    let E := num 3+num 3
    let K := scalarAt (succ data.cutoff) x
    let C := ap2 (sumF (terminalCostBody grid horizon data)) K x
    let T := scalarAt horizon x
    let F := E*succ S+succ S*succ S*E
    (Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh l₀)) L₀) →
    (Γ ⊢[PRAAx] le (clock S a Q N r) l₀) →
    (Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh l₁)) L₁) →
    (Γ ⊢[PRAAx] le (clock S a Q N r) l₁) →
    (Γ ⊢[PRAAx] distanceBounded (sum (entryBody grid horizon U V data) K x)
      (sum (entryBody grid horizon W Z data) K x) (K*(C*(T*E+F))) (unit r)) := by
  intro S a N E K C T F hL₀ hl₀ hL₁ hl₁
  let w := inst2 physicalBody i (physicalData S a Q N r)
  have read (u v : PTm 1) (l L : PTm n)
      (hu : Γ ⊢[PRAAx] scalarAt u x ≐ physicalNumerator grid x Q l L r i)
      (hv : Γ ⊢[PRAAx] scalarAt v x ≐ physicalDenominator grid x Q l L r i)
      (hL : Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh l)) L)
      (hl : Γ ⊢[PRAAx] le (clock S a Q N r) l) :
      Γ ⊢[PRAAx] le one (scalarAt v x) ⋏ lt (scalarAt u x) (scalarAt v x) ⋏
        le (scalarAt v x) (succ S*monus (scalarAt v x) (scalarAt u x)) ⋏
        distanceBounded (radiusPoint (scalarAt u x) (scalarAt v x)) w (num 3) (unit r) := by
    have base := physical_ratio_at grid x Q l L r i hS ha hQ hi hsmall hL hl
    have pos := le_congr (.eqRefl one) hv.eqSymm base.andE₁
    have proper := lt_congr hu.eqSymm hv.eqSymm base.andE₂.andE₁
    have gap := le_congr hv.eqSymm (congrMul (.eqRefl (succ S)) (congrMonus hv.eqSymm hu.eqSymm)) base.andE₂.andE₂.andE₁
    have near := distance_congr (radius_congr hu.eqSymm hv.eqSymm) (.eqRefl w)
      (.eqRefl _) (.eqRefl _) base.andE₂.andE₂.andE₂
    exact .andI pos (.andI proper (.andI gap near))
  have first := read U V l₀ L₀ hU hV hL₀ hl₀
  have second := read W Z l₁ L₁ hW hZ hL₁ hl₁
  exact original_entry_fold_against_common_observation grid horizon U V W Z data x S S w (num 3) (num 3) (unit r)
    (unit_positive r) first.andE₁ second.andE₁ first.andE₂.andE₁ second.andE₂.andE₁
    first.andE₂.andE₂.andE₁ second.andE₂.andE₂.andE₁ first.andE₂.andE₂.andE₂ second.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPhysicalEntryFold
