import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridRadialRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridVolume

/-! Sum the original radial Gaussian observations on the actual signed
word grid. The finite cofinal discrepancy is charged at the box volume. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedRadialQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (decayF)
open GaussianNamedFiniteProduct (sample subst_sample)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_congr_bounded termsEqual)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power)
open GaussianRationalRiemannRefinement (weight termsDistance)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (tupleBody tupleData tupleSum tuple_body_at)
open GaussianRationalDistanceOrder (distance_congr)
open TerminalSchurGaussianGridRadialProduct (axisF weighted_word)
open TerminalSchurGaussianGridRadialReference (radialData)
open TerminalSchurGaussianGridRadialRate (error unweighted)
open TerminalSchurGaussianSignedGrid (signedTensorBody)
open TerminalSchurGaussianSignedNodes (left step)
open TerminalSchurGaussianTensorGrid (axisData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p D M a C E c d : PTm n) := pairVector 7 ![p,D,M,a,C,E,c,d]
def makeBody (f : PTm 9) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) f

def unweightedProgram : PTm 9 :=
  let z := TerminalSchurGaussianSignedNodes.data (var 3) (var 0) (var 4) (var 5)
  sample axisF (var 1) (var 2) (TerminalSchurGaussianGridRadialProduct.data (var 6) (var 7) (var 8) z)

def radialProgram : PTm 9 :=
  let z := TerminalSchurGaussianSignedNodes.data (var 3) (var 0) (var 4) (var 5)
  ap2 decayF (var 1) (radialData (var 2) (var 6) (var 7) (var 8) z)

abbrev unweightedBody : PTm 2 := makeBody unweightedProgram
abbrev radialBody : PTm 2 := makeBody radialProgram

@[simp] theorem subst_data {m : ℕ} (ρ : Fin n → PTm m) (p D M a C E c d : PTm n) :
    Syn.subst ρ (data p D M a C E c d) =
      data (Syn.subst ρ p) (Syn.subst ρ D) (Syn.subst ρ M) (Syn.subst ρ a)
        (Syn.subst ρ C) (Syn.subst ρ E) (Syn.subst ρ c) (Syn.subst ρ d) := by
  simp only [data,pairVector,subst_pairT,Matrix.cons_val_zero,Matrix.cons_val_succ]

private theorem make_at (f : PTm 9) (p D M a C E c d w : PTm n) :
    Γ ⊢[PRAAx] inst2 (makeBody f) w (data p D M a C E c d) ≐
      Syn.subst (Matrix.vecCons w ![p,D,M,a,C,E,c,d]) f :=
  subst_pairVector_eq f w ![p,D,M,a,C,E,c,d]

theorem unweighted_at (p D M a C E c d w : PTm n) :
    let z := TerminalSchurGaussianSignedNodes.data M w a C
    Γ ⊢[PRAAx] inst2 unweightedBody w (data p D M a C E c d) ≐
      sample axisF p D (TerminalSchurGaussianGridRadialProduct.data E c d z) := by
  intro z
  simpa [unweightedBody,unweightedProgram,z] using (make_at (Γ := Γ) unweightedProgram p D M a C E c d w)

theorem radial_at (p D M a C E c d w : PTm n) :
    let z := TerminalSchurGaussianSignedNodes.data M w a C
    Γ ⊢[PRAAx] inst2 radialBody w (data p D M a C E c d) ≐ ap2 decayF p (radialData D E c d z) := by
  intro z
  simpa [radialBody,radialProgram,radialData,z,GaussianEulerIntegrandName.decayData,
    GaussianGammaFiniteApproximantName.exponentialInputData,GaussianNameBounds.subst_U] using
      (make_at (Γ := Γ) radialProgram p D M a C E c d w)

private theorem factor_width (p D M a C E c d : PTm n) :
    let W := power (weight C E M) D
    let N := pw (two*M) D
    let y := TerminalSchurGaussianSignedGrid.data M (axisData p M a C E c d)
    Γ ⊢[PRAAx] tupleSum signedTensorBody (two*M) D y ≐ qmul W (sum unweightedBody N (data p D M a C E c d)) := by
  intro W N y
  let f := tupleBody signedTensorBody
  let w := tupleData (two*M) D y
  let g := multiplyBody unweightedBody
  let x := data p D M a C E c d
  have terms : Γ ⊢[PRAAx] termsEqual f g N w (pairT W x) := by
    unfold termsEqual
    ipra_enter [_inside] using [w,x,W,y,N,subst_data,GaussianRationalTupleExpansion.subst_tupleData,
      TerminalSchurGaussianSignedGrid.subst_data,TerminalSchurGaussianTensorGrid.subst_axisData,
      GaussianRationalReciprocal.subst_power,GaussianRationalRiemannRefinement.subst_weight]
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let y' := TerminalSchurGaussianSignedGrid.data (s M) (axisData (s p) (s M) (s a) (s C) (s E) (s c) (s d))
    let W' := power (weight (s C) (s E) (s M)) (s D)
    let x' := data (s p) (s D) (s M) (s a) (s C) (s E) (s c) (s d)
    let Δ := lt i (s N) :: Γ.map Fm.shift
    have first := tuple_body_at (Γ := Δ) signedTensorBody (two*s M) (s D) y' i
    have factor := weighted_word (Γ := Δ) (s p) (s M) (s a) (s C) (s E) (s c) (s d) i (s D)
    have finish := (multiply_body_at (Γ := Δ) unweightedBody W' i x').eqTrans
      (qmul_congr (.eqRefl _) (unweighted_at (s p) (s D) (s M) (s a) (s C) (s E) (s c) (s d) i))
    have whole := first.eqTrans (factor.eqTrans finish.eqSymm)
    simpa only [Δ,N,s,i,f,g,y',W',x',Syn.shift,subst_ap2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,pw,two,one] using whole
  exact (GaussianRationalFiniteSum.sum_congr_bounded f g N w (pairT W x) terms).eqTrans
    (sum_multiply unweightedBody W N x)

/-- The rounded Gaussian's original signed quadrature and the direct
radial observations on its very same nodes have a volume-paid bound. -/
theorem distance (p q r k M a C E c d D : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le k p) (hq : Γ ⊢[PRAAx] le k q) (hr : Γ ⊢[PRAAx] le k r) :
    let y := TerminalSchurGaussianSignedGrid.data M (axisData p M a C E c d)
    let N := pw (two*M) D
    let W := power (weight C E M) D
    Γ ⊢[PRAAx] distanceBounded (tupleSum signedTensorBody (two*M) D y)
      (qmul W (sum radialBody N (data r D M a C E c d))) (error D*pw (two*C) D) (unit k*pw E D) := by
  intro y N W
  let x := data p D M a C E c d
  let Y := data r D M a C E c d
  have rows : Γ ⊢[PRAAx] termsDistance unweightedBody radialBody N x Y (error D) (unit k) := by
    unfold termsDistance
    ipra_enter [_inside] with [hM,ha,hE,hc,hd,hp,hq,hr] using
      [x,Y,N,subst_data,TerminalSchurGaussianGridRadialRate.error,GaussianNamedFiniteProduct.subst_amplification,
        GaussianNameRingLaws.three,GaussianCoefficientNameBounds.subst_unit]
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let z := TerminalSchurGaussianSignedNodes.data (s M) i (s a) (s C)
    have hz : _ ⊢[PRAAx] le one (step z) := le_congr (.eqRefl _) (fst_pair _ _).eqSymm hM
    have hleft : _ ⊢[PRAAx] le one (left z) := le_congr (.eqRefl _) (snd_pair _ _).sndE.fstE.eqSymm ha
    have near := unweighted (s p) (s q) (s r) (s k) (s D) (s E) (s c) (s d) z hleft hz hE hc hd hp hq hr
    exact distance_congr (unweighted_at (s p) (s D) (s M) (s a) (s C) (s E) (s c) (s d) i).eqSymm
      (radial_at (s r) (s D) (s M) (s a) (s C) (s E) (s c) (s d) i).eqSymm (.eqRefl _) (.eqRefl _) near
  have raw := TerminalSchurGaussianGridVolume.weighted_sum_error unweightedBody radialBody D M C E x Y
    (error D) (unit k) hM hE (unit_positive k) rows
  exact distance_congr (factor_width p D M a C E c d).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) raw

#print axioms distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedRadialQuadrature
