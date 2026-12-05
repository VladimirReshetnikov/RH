import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianCommonDenominatorSum

/-! The unsigned integer moment columns used by the signed gamma budget
are exactly the power moments of the geometric normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralMomentReadback

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaWindow (kernelWeight)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaGeometricNormalization (momentBody normalized_against_moment)
open SignedGammaGeometricDifferences (samples)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power qone subst_power)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalLowerBounds (lower)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply radius_power subst_radiusPoint)
open GaussianCommonDenominatorSum (radiusBody radiusData radius_body_at radius_sum subst_radiusData)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianScalarExponentialProductTail (termsBounded)
open GaussianPolynomialForwardDifferenceNormalization (normalized)
open GaussianRationalPowerDifference (budget)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal unsigned amplitude, before the moment adds i^K. -/
def amplitudeNumerator (grid : Grid) (f : PTm 2) : PTm 2 :=
  let x := var 1
  let k := Grid.scalarAt grid.order x
  f*pw (Grid.scalarAt grid.scale x) k*pw (Grid.scalarAt grid.denominator x) k*grid.weight

def amplitudeBody (grid : Grid) (f : PTm 2) : PTm 2 :=
  radiusPoint (amplitudeNumerator grid f) one

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (b : PTm 1) (x : PTm n) :
    Syn.subst σ (Grid.scalarAt b x) = Grid.scalarAt b (Syn.subst σ x) := by
  simp only [Grid.scalarAt, Syn.subst_subst]

theorem amplitude_at (grid : Grid) (f : PTm 2) (i x : PTm n) :
    inst2 (amplitudeBody grid f) i x =
      radiusPoint (inst2 f i x*pw (Grid.scalarAt grid.scale x) (Grid.scalarAt grid.order x)*
        pw (Grid.scalarAt grid.denominator x) (Grid.scalarAt grid.order x)*inst2 grid.weight i x) one := by
  simp only [amplitudeBody,amplitudeNumerator,inst2,subst_radiusPoint,PTm.subst_mul,pw,subst_ap2,
    one,PTm.subst_succ,PTm.subst_zero,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- An unsigned integer cap gives the norm bound needed by the
normalized geometric difference estimate. -/
theorem amplitude_bounded (grid : Grid) (f : PTm 2) (N x W : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 (amplitudeNumerator grid f) (var 0) (Syn.shift x)) (Syn.shift W))) :
    Γ ⊢[PRAAx] termsBounded (amplitudeBody grid f) N x W one := by
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let U := inst2 (amplitudeNumerator grid f) i y
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have reinsert :
      (fun j => Syn.subst (Syn.inst i) (Syn.up (fun a : Fin n => (var a.succ : PTm (n+1))) j)) = var := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [i]
    · simp
  have rule : Γ.map Fm.shift ⊢[PRAAx] lt i (Syn.shift N) ⟶ le U (Syn.shift W) := by
    simpa only [Fm.shift,Fm.subst_all,Fm.subst_subst,reinsert,Fm.subst_id,i,U,y] using Prf.allE i h.shift
  have cap : Δ ⊢[PRAAx] le U (Syn.shift W) := .impE rule.wk Prf.hyp0
  have size : Δ ⊢[PRAAx] bounded (radiusPoint U one) (Syn.shift W) one :=
    bounded_radius_mono_one cap (radius_bounded U one (le_refl one))
  simpa only [Δ,amplitudeBody,U,i,y,inst2,subst_radiusPoint,Syn.shift,one,PTm.subst_succ,PTm.subst_zero]
    using size

private def integerMomentBody (grid : Grid) (f : PTm 2) : PTm 2 :=
  f*(pw (Grid.scalarAt grid.scale (var 1)) (Grid.scalarAt grid.order (var 1))*
    kernelWeight (var 0) (Grid.scalarAt grid.denominator (var 1)) (Grid.scalarAt grid.order (var 1)) grid.weight)

private theorem moment_at (f : PTm 2) (p i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (momentBody f) i (pairT p k) ≐
      qmul (inst2 f i (fstT p)) (power (radiusPoint i one) k) := by
  let x := pairT p k
  have fst : Γ ⊢[PRAAx] fstT x ≐ p := fst_pair p k
  have snd : Γ ⊢[PRAAx] sndT x ≐ k := snd_pair p k
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (momentBody f) ≐ _
  simp only [momentBody,GaussianRationalHorner.subst_qmul,subst_power,subst_radiusPoint,
    subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    one,PTm.subst_succ,PTm.subst_zero]
  ipra_congr (qmul (inst2 f (var 0) (fstT (var 1))) (power (radiusPoint (var 0) one) (var 2)) : PTm 3)
    with [.eqRefl i,fst,snd]

private theorem literal_row (grid : Grid) (f : PTm 2) (p i : PTm n) :
    let x := fstT p
    let k := Grid.scalarAt grid.order x
    Γ ⊢[PRAAx] inst2 (momentBody (amplitudeBody grid f)) i (pairT p k) ≐
      radiusPoint (inst2 (integerMomentBody grid f) i x) one := by
  intro x k
  let s := Grid.scalarAt grid.denominator x
  let a := Grid.scalarAt grid.scale x
  let X := inst2 f i x*pw a k*pw s k*inst2 grid.weight i x
  have pow : Γ ⊢[PRAAx] power (radiusPoint i one) k ≐ radiusPoint (pw i k) one :=
    (radius_power i one k (le_refl one)).eqTrans (radius_congr (.eqRefl _) (pw_base_one k))
  have num : Γ ⊢[PRAAx] X*pw i k ≐ inst2 (integerMomentBody grid f) i x := by
    simp only [X,a,s,k,integerMomentBody,kernelWeight,inst2,Grid.scalarAt,PTm.subst_mul,subst_ap2,
      Syn.subst_subst,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_ring
  have row : Γ ⊢[PRAAx] inst2 (momentBody (amplitudeBody grid f)) i (pairT p k) ≐
      qmul (radiusPoint X one) (power (radiusPoint i one) k) := by
    simpa only [X,a,s,x,k,amplitude_at] using
      (moment_at (Γ := Γ) (amplitudeBody grid f) p i k)
  exact row.eqTrans ((qmul_congr (.eqRefl _) pow).eqTrans
    ((radius_multiply X one (pw i k) one (le_refl one) (le_refl one)).eqTrans
      (radius_congr num (one_mul one))))

/-- The exact Gaussian moment of an unsigned column is the actual integer
moment used in the signed gamma budget, placed on the real axis. -/
theorem component_readback (grid : Grid) (f : PTm 2) (p N : PTm n) :
    let x := fstT p
    let k := Grid.scalarAt grid.order x
    Γ ⊢[PRAAx] sum (momentBody (amplitudeBody grid f)) N (pairT p k) ≐
      radiusPoint (componentMoment grid f N x) one := by
  intro x k
  let A := momentBody (amplitudeBody grid f)
  let F := integerMomentBody grid f
  let L := pairT p k
  let R := radiusData one one x
  have eq : Γ ⊢[PRAAx] termsEqual A (radiusBody F) N L R := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let p' := Syn.shift p
    let X := fstT p'
    let K := Grid.scalarAt grid.order X
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have e := literal_row (Γ := Δ) grid f p' i
    have dst : Δ ⊢[PRAAx] inst2 (radiusBody F) i (radiusData one one X) ≐ radiusPoint (inst2 F i X) one :=
      (radius_body_at F one one X i).eqTrans (radius_congr (one_mul _) (.eqRefl _))
    have row : Δ ⊢[PRAAx] inst2 A i (pairT p' K) ≐ inst2 (radiusBody F) i (radiusData one one X) :=
      e.eqTrans dst.eqSymm
    simpa only [termsEqual,Δ,i,p',X,K,A,F,L,R,x,k,Syn.shift,subst_pairT,subst_radiusData,
      subst_fstT,PTm.subst_succ,PTm.subst_zero,Grid.scalarAt,Syn.subst_subst] using row
  have lift := GaussianRationalFiniteSum.sum_congr_bounded A (radiusBody F) N L R eq
  have integer := (radius_sum (Γ := Γ) F one one x N (le_refl one)).eqTrans
    (radius_congr (one_mul _) (.eqRefl _))
  exact lift.eqTrans integer

/-- The actual geometric cutoff and grid weight agree in the rational
moment and in the integer signed gamma sums. -/
theorem geometric_component_readback (grid : Grid) (horizon : PTm 1) (f : PTm 2) (p : PTm n) :
    let g := geometricGrid grid horizon
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt g.order x
    Γ ⊢[PRAAx] sum (momentBody (amplitudeBody g f)) N (pairT p k) ≐
      radiusPoint (componentMoment g f N x) one :=
  component_readback (geometricGrid grid horizon) f p (Grid.scalarAt horizon (fstT p))

/-- Readback of a signed source column, with its original positive
and negative integer moments preserved on the two sides of the subtraction. -/
theorem geometric_signed_readback (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2) (p : PTm n) :
    let g := geometricGrid grid horizon
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt g.order x
    Γ ⊢[PRAAx] qsub
        (sum (momentBody (amplitudeBody g fpos)) N (pairT p k))
        (sum (momentBody (amplitudeBody g fneg)) N (pairT p k)) ≐
      qsub (radiusPoint (componentMoment g fpos N x) one)
        (radiusPoint (componentMoment g fneg N x) one) :=
  qsub_congr (geometric_component_readback grid horizon fpos p)
    (geometric_component_readback grid horizon fneg p)

/-- The approximation theorem targets the actual unsigned integer moment
of the original geometric-grid column. -/
theorem normalized_against_component (grid : Grid) (horizon : PTm 1) (f : PTm 2)
    (p W A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hne : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (Grid.scalarAt horizon (fstT p)*A) B)
    (hWeight : Γ ⊢[PRAAx] termsBounded (amplitudeBody (geometricGrid grid horizon) f)
      (Grid.scalarAt horizon (fstT p)) (fstT p) W one) :
    let g := geometricGrid grid horizon
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt g.order x
    Γ ⊢[PRAAx] distanceBounded
      (normalized (samples (amplitudeBody g f) p N (succ k) zero) k (qsub (sndT p) qone))
      (radiusPoint (componentMoment g f N x) one)
      (N*(W*budget (N+N) (N*(N*A)) k)) B := by
  intro g x N k
  have h := normalized_against_moment (amplitudeBody g f) p N k W A B D hB hD hu hne hstep hsmall hWeight
  exact distance_congr (.eqRefl _) (geometric_component_readback grid horizon f p) (.eqRefl _) (.eqRefl _) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralMomentReadback
