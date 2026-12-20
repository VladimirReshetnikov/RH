import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelReference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDiskPoint

/-! At every point of the initial disk the prime quadrature may use
the true exponent. Only the comparison to character tables uses a
rounded vertex. The final model has the removable pole filled in. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDiskModel

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightLinks (natural_reciprocal_bound)
open FarRightSums (twistedRoots)
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourInitialChart (s a b j)
open RHContourInitialDeterminant (at_vertex_model clocks)
open RHContourInitialDiskPoint (exactPoint roundedPoint coordinates chart_at cost)
open RHContourInitialModel (cutoff)
open RHContourInitialRound (column row rounded_vertex)
open RHContourInitialTransfer (mesh source rounded)
open RHContourInitialVariation (rate transfer)
open RHContourInitialVertex (prime)
open RHContourMellinModel (regular normalizer)
open RHContourQueryStages (guards)
open RHContourRealCentre (point)
open RHContourRealModelReference (continuedModel anchor distance_to_continued)
open RHContourRealPath (scale)
open SignedGammaWindowSelection.Grid (scalarAt)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartOne chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def error (q d J A F : PTm n) :=
  one+((RHContourQueryModel.cost q d J+one)+one)+A*(two*F)

private theorem subtract (a x y m : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded x y one (unit (succ m))) :
    Γ ⊢[PRAAx] distanceBounded (qsub a x) (qsub a y) one (unit m) := by
  have near := GaussianExponentialReference.dyadic_weaken x y one m _ (le_succ_self m) h
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive _) near)

theorem at_point (h : Grid) (P z B z' B' : PTm 1)
    (q d J k x L m t l K rb κ W E D v R F A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (twist : Γ ⊢[PRAAx] scalarAt h.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt h.source.modulus x ≐ q)
    (src : Γ ⊢[PRAAx] source h k x L (succ m))
    (pay : Γ ⊢[PRAAx] clocks h P q d k x L m R)
    (stages : Γ ⊢[PRAAx] guards q d J t l m)
    (hW : Γ ⊢[PRAAx] le two W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (E*D)) (hv : Γ ⊢[PRAAx] bounded v (num 64) one)
    (hR : Γ ⊢[PRAAx] le one R) (hF : Γ ⊢[PRAAx] le one F)
    (wide : Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W E D))
    (fine : Γ ⊢[PRAAx] le (mesh k L (succ m)) R)
    (data : Γ ⊢[PRAAx] RHContourInitialPrime.pair z B z' B' x (a W E D v) (b W E D v) (j W E D v)
      (column W E D v R) R (row W E D v R)) :
    let u := regular q J t l
    let w := twistedRoots q d J t
    let r := chartOrigin J
    let f := normalizer q
    let c := point J W E D zero
    let Q := prime h z B (panels h (cutoff k) x) x
    (Γ ⊢[PRAAx] le (cost u w F*unit m) R) →
    (Γ ⊢[PRAAx] factorsApart u c one F) → (Γ ⊢[PRAAx] factorsApart w c one F) →
    (Γ ⊢[PRAAx] factorsApart u (chartOne r) one (two*F)) →
    (Γ ⊢[PRAAx] factorsApart w (chartOne r) one (two*F)) →
    (Γ ⊢[PRAAx] distanceBounded κ (anchor f r u w) A (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded (windowSide K (chartPole r rb) κ f (s W E D v) Q)
      (continuedModel K rb f r u w (exactPoint J W E D v)) (error q d J A F) (unit m)) := by
  intro u w r f c Q hr hu hw hu₁ hw₁ sample
  let Q' := prime h z' B' (panels h (cutoff k) x) x
  let X := exactPoint J W E D v
  let Y := roundedPoint J W E D v R
  have read := chart_at J W E D v (le_trans Common.one_le_two hW) hE hD
  have h₂ := Common.one_le_mul _ _ Common.one_le_two hF
  have hm := unit_positive (Γ := Γ) m
  ipra_rcases rounded_vertex W E D v R hW hE hD room hv hR as ⟨left,right,vert,_⟩
  ipra_rcases coordinates J W E D v R u w F m hW hE hD room hv hR hF wide hr hu hw as
    ⟨near,hx,hy⟩
  have table := at_vertex_model h P z' B' q d J k x L m _ R _ t l K rb κ
    hq hd odd cop hR left right vert twist modulus src pay stages
    data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂
  have paid : Γ ⊢[PRAAx] le (rate u w (two*F)*unit m) R :=
    le_trans (mul_le_mul_right _ (le_add_left _ _)) hr
  have move := transfer K rb κ f r u w X Y (two*F) R Q' _ m h₂ hR
    (natural_reciprocal_bound (count q)) hx hy near paid table
  have bridge : Γ ⊢[PRAAx] distanceBounded (windowSide K (chartPole r rb) κ f (chartPoint r X) Q)
      (windowSide K (chartPole r rb) κ f (chartPoint r X) Q') one (unit m) :=
    subtract _ _ _ m (rounded h z B z' B' k x L (succ m) W E D v R src hW hE hD room hv hR fine data)
  have anchorError := distance_to_continued K rb κ f r u w X one (two*F) one (two*F) A (unit m)
    (le_refl _) h₂ (le_refl _) h₂ hm sample hx.andE₁ hu₁ hx.andE₂.andE₁ hw₁ hx.andE₂.andE₂.andE₁
    (lower_congr (by ipra_gauss_eq using [chartPoint,chartOne]) (.eqRefl _) (.eqRefl _)
      hx.andE₂.andE₂.andE₂)
  ipra_rw [← read]
  exact distance_triangle_same _ _ _ _ _ _ hm (distance_triangle_same _ _ _ _ _ _ hm bridge move)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) anchorError)

#print axioms at_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDiskModel
