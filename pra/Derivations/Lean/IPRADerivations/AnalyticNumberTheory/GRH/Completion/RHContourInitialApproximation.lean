import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists

/-! Pointwise approximation of the regularized model by the signed
Laplace table. The stage and denominator guards belong to the fixed
datum. Both prime transforms are evaluated on its extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialApproximation

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourChartPoles (pole)
open RHContourInitialBudget (cost input clocks_at)
open RHContourInitialChart (a b j)
open RHContourInitialCosts (degree)
open RHContourInitialDiskModel (at_point)
open RHContourInitialDiskPoint (exactPoint)
open RHContourInitialPaid (window source_at guards)
open RHContourInitialPrime (count)
open RHContourInitialRound (column row)
open RHContourInitialSplit (table)
open RHContourMellinModel (normalizer regular)
open RHContourMellinWindow (weightBody)
open RHContourQuery (same)
open RHContourRealCentre (point)
open RHContourRealIndex (indexed)
open RHContourRealModelReference (anchor continuedModel)
open RHContourRealPath (scale)
open SignedGammaWindowSelection.Grid (scalarAt)
open TubeMarksNodes (factorsApart)
open VerticalSchemaLists (apart_mono)
open WeightedContourRH (chartOrigin chart_point_centered)
open WeightedContourTables (chartOne chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def opening (q d J t l m W E D κ F T : PTm n) :=
  let R := regular q J t l
  let S := twistedRoots q d J t
  let c := point J W E D zero
  let r := chartOrigin J
  le one F ⋏ le (one*num 128*(two*F)) (scale W E D) ⋏
  factorsApart R c one F ⋏ factorsApart S c one F ⋏
  factorsApart R (chartOne r) one F ⋏ factorsApart S (chartOne r) one F ⋏
  distanceBounded κ (anchor (normalizer q) r R S) T (unit m)

ipra_subst opening [SegmentPositivityTwisted.subst_twistedRoots]

variable (g h : Grid) (r : PTm 1)

def signed (x k m K κ n₀ : PTm n) :=
  table g (indexed (weightBody h) r) (degree k (succ m) K κ n₀) (count g k x) x

ipra_subst signed

theorem compare (P z B z' B' : PTm 1)
    (x y₀ y q d J k L m t l p W C E D K κ A H R F T n₀ e v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ready : Γ ⊢[PRAAx] input g h r P x y₀ q d J k L m t l p W C E D K κ A H R F)
    (model : Γ ⊢[PRAAx] opening q d J t l m W E D κ F T)
    (paid : Γ ⊢[PRAAx] le (cost q d J A H T F*unit e) (unit m))
    (hv : Γ ⊢[PRAAx] bounded v (num 64) one)
    (fixed : Γ ⊢[PRAAx] same h y₀ y)
    (obs : Γ ⊢[PRAAx] scalarAt P y₀ ≐ scalarAt P y)
    (data : Γ ⊢[PRAAx] RHContourInitialPrime.pair z B z' B' y (a W E D v) (b W E D v) (j W E D v)
      (column W E D v R) R (row W E D v R)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (signed g h r x k m K κ n₀) v)
      (continuedModel K (pole J C E) (normalizer q) (chartOrigin J)
        (regular q J t l) (twistedRoots q d J t) (exactPoint J W E D v)) one (unit e) := by
  unfold input at ready
  ipra_rcases ready as ⟨raw,clocks,stages,twist,modulus,hR,fine,large⟩
  simp only [opening] at model
  ipra_rcases model as ⟨hF,wide,hu,hw,hu₁,hw₁,sample⟩
  have first := window g h r z B x y₀ y n₀ k L (succ m) p W C E D K κ _ A H v
    raw fixed hv data.andE₁ data.andE₂.andE₁
  unfold guards at raw
  ipra_rcases raw as ⟨route,hW,room,_,_,_,_,_,_,base,_⟩
  have hE := route.andE₂.andE₁
  have hD := route.andE₂.andE₂.andE₁
  have h₂ := Common.one_le_mul _ _ Common.one_le_two hF
  have second := at_point h P z B z' B' q d J k y L m t l K (pole J C E) κ W E D v R F T
    hq hd odd cop (fixed.andE₁.andE₁.eqSymm.eqTrans twist)
    (fixed.andE₁.andE₂.andE₁.eqSymm.eqTrans modulus) (source_at h k y₀ y L (succ m) base fixed)
    (clocks_at h P _ _ _ _ _ _ _ _ clocks fixed obs) stages hW hE hD room hv hR hF wide fine
    data large hu hw (apart_mono _ _ _ _ _ _ hF h₂ (by ipra_le!) hu₁)
    (apart_mono _ _ _ _ _ _ hF h₂ (by ipra_le!) hw₁) sample
  have poleAt : Γ ⊢[PRAAx] chartPole (chartOrigin J) (pole J C E) ≐ radiusPoint C E :=
    chart_point_centered J C E zero zero hE
  ipra_rw [poleAt] at second
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive m) (unit_positive e)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive m)
      (GaussianExponentialReference.dyadic_weaken _ _ _ m _ (le_succ_self m) first) second)

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialApproximation
