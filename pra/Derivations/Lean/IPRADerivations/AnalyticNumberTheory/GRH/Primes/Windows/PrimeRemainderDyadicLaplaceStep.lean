import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceFiniteStep

/-! On a fixed dyadic window the exact logarithmic Taylor arguments
have a precision-independent numerical bound. The actual positive
rows therefore discharge the geometric premises of the finite step. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (bounded_radius_mono unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveRadiusFiniteSum (rowBounds)
open GaussianRationalExponentialTail (cutoff)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderDyadicCutoffBound (dyadic_mesh_factor)
open PrimeRemainderDyadicLaplaceLogNode (logPoint)
open PrimeRemainderDyadicLaplaceQuadrature
  (Grid argument argumentBody argument_body_at meshScale nearAt nearRows nodeDen nodeNum positive_grid
    positive_row sourceReady subst_sourceReady weight weightBody weight_body_at)
open PrimeRemainderFractionalHarmonicLog (fractionalLog harmonic_suffix_bound)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyCaps)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open PrimeRemainderPositiveLaplaceTail (argumentBounds positive_self_radius)
open RationalArgmin (rationalLE)
open RationalValueBounds (positive_cancel)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (s : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt s x) = scalarAt s (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

/-- The actual cleared harmonic logarithm at a/b is bounded by any
integer K covering a/b, uniformly in both original harmonic clocks. -/
theorem log_uniform_bound (a b m H K : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le b a) (hK : Γ ⊢[PRAAx] le a (K*b)) :
    Γ ⊢[PRAAx] bounded (logPoint a b m H) K one := by
  let F := fact H
  let G := fractionalLog a b m F
  let A := b*m
  let t := monus (a*m) A
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hb hm
  have hF := GammaEulerMesh.factorial_positive (Γ := Γ) H
  have address : Γ ⊢[PRAAx] a*m ≐ A+t := eq_add_of_le (mul_le_mul_right m ha)
  have eq : Γ ⊢[PRAAx] monus (S (A+t) F) (S A F) ≐ G :=
    congrMonus (congrAp2 (sumF hB) address.eqSymm (.eqRefl _)) (.eqRefl _)
  have h : Γ ⊢[PRAAx] le (A*G) (t*F) :=
    le_congr (congrMul (.eqRefl _) eq) (.eqRefl _) (harmonic_suffix_bound A F t)
  have leK : Γ ⊢[PRAAx] le t (K*A) :=
    le_trans (Common.monus_le_self _ _) (le_congr (.eqRefl _) (mul_assoc _ _ _) (mul_le_mul_right m hK))
  have scaled := le_trans h (mul_le_mul_right F leK)
  have cap : Γ ⊢[PRAAx] le G (K*F) :=
    positive_cancel hA (le_congr (.eqRefl _) (by ipra_ring) scaled)
  exact bounded_radius_mono (logPoint a b m H) G F K one hF (le_refl one)
    (le_congr (Common.mul_one_right G).eqSymm (.eqRefl _) cap) (radius_bounded G F hF)

def shortShift (g : Grid) (x : PTm n) : Fm PTm n :=
  le (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x)

def rightCovered (g : Grid) (M x K : PTm n) : Fm PTm n :=
  le (nodeNum g M x) (K*nodeDen g x)

ipra_subst shortShift [subst_scalarAt]
ipra_subst rightCovered [nodeNum,nodeDen,subst_scalarAt]

private theorem argument_at (g : Grid) (i x K : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (shift : Γ ⊢[PRAAx] shortShift g x) (hK : Γ ⊢[PRAAx] rightCovered g i x K) :
    Γ ⊢[PRAAx] bounded (argument g i x) K one := by
  let a := nodeNum g i x
  let b := nodeDen g x
  let m := meshScale g x
  let u := scalarAt g.shiftNumerator x
  let v := scalarAt g.shiftDenominator x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hm : Γ ⊢[PRAAx] le one m :=
    (dyadic_mesh_factor (scalarAt g.logClock x) (scalarAt g.gridClock x) hs.andE₁).andE₁
  have hv : Γ ⊢[PRAAx] le one v := hs.andE₂.andE₂.andE₁
  have hf : Γ ⊢[PRAAx] bounded (radiusPoint u v) one one :=
    bounded_radius_mono _ _ _ _ _ hv (le_refl one)
      (le_congr (Common.mul_one_right u).eqSymm (one_mul v).eqSymm shift) (radius_bounded u v hv)
  have hlog := log_uniform_bound a b m (scalarAt g.source.horizon x) K hb hm ha hK
  have prod := GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) hf hlog
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (one_mul K) (one_mul one) prod

/-- The compact window bound holds on the literal mesh for every row,
with the same integer K regardless of dyadic, log or root precision. -/
theorem argument_grid_bound (g : Grid) (M x K : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (shift : Γ ⊢[PRAAx] shortShift g x) (cover : Γ ⊢[PRAAx] rightCovered g M x K) :
    Γ ⊢[PRAAx] argumentBounds (argumentBody g) M x K := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  let y := Syn.shift x
  let k := Syn.shift K
  let j : PTm (n+1) := var 0
  have css : Δ ⊢[PRAAx] sourceReady g y := by
    simpa only [Δ,y,Fm.shift,subst_sourceReady,Syn.shift] using hs.shift.wk
  have sh : Δ ⊢[PRAAx] shortShift g y := by
    simpa only [Δ,y,Fm.shift,subst_shortShift,Syn.shift] using shift.shift.wk
  have cov : Δ ⊢[PRAAx] rightCovered g (Syn.shift M) y k := by
    simpa only [Δ,y,k,Fm.shift,subst_rightCovered,Syn.shift] using cover.shift.wk
  have hi : Δ ⊢[PRAAx] lt j (Syn.shift M) := Prf.hyp0
  have node : Δ ⊢[PRAAx] le (nodeNum g j y) (nodeNum g (Syn.shift M) y) :=
    add_le_add_left _ (add_le_add_left _ (le_of_lt hi))
  simpa only [argument_body_at,y,j,k] using
    argument_at g j y k css sh (le_trans node cov)

private theorem weight_grid_radius (g : Grid) (M N x : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x) :
    Γ ⊢[PRAAx] rowBounds (weightBody g) (weightBody g) M x x := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  let y := Syn.shift x
  let j : PTm (n+1) := var 0
  have hs' : Δ ⊢[PRAAx] sourceReady g y := by
    simpa only [Δ,y,Fm.shift,subst_sourceReady,Syn.shift] using hs.shift.wk
  have cover : Δ ⊢[PRAAx] le (Syn.shift M) (Syn.shift N) := by
    simpa only [Δ,Fm.shift,subst_le,Syn.shift] using hMN.shift.wk
  have inRange : Δ ⊢[PRAAx] lt j (Syn.shift N) := lt_of_lt_of_le Prf.hyp0 cover
  have near : Δ ⊢[PRAAx] nearAt g j y := hn.allOpen.wk.impE inRange
  have row := positive_row g j y hs' near
  simpa only [weight_body_at,j,y] using positive_self_radius (weight g j y) row.andE₁ row.andE₂.andE₁

/-- Specialize the finite leftward induction to the actual dyadic
Laplace quadrature. The disk's Cauchy coefficient budget is the
remaining analytic input on these same finite moments. -/
theorem dyadic_finite_step (g : Grid) (M N x B K p k : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x)
    (shift : Γ ⊢[PRAAx] shortShift g x) (cover : Γ ⊢[PRAAx] rightCovered g M x K) :
    let f := weightBody g
    let h := argumentBody g
    let t := binaryLength (B+one)
    let J := cutoff K t
    (Γ ⊢[PRAAx] le (num 4*J) p) →
    (Γ ⊢[PRAAx] cauchyCaps f h N J x B p) →
    (Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix f h M J x)) (fstT (radiusPoint (two*(B+one)) one)) ⋏
      distanceBounded (shiftedPrefix f h M (J+k) x) (shiftedPrefix f h M J x) one one) := by
  intro f h t J pay cauchy
  have positive := positive_grid g N x hs hn
  exact PrimeRemainderPositiveLaplaceFiniteStep.finite_positive_step f h M N x B K p k hMN
    positive.andE₁ positive.andE₂ (weight_grid_radius g M N x hMN hs hn)
    (argument_grid_bound g M x K hs shift cover) pay cauchy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceStep
