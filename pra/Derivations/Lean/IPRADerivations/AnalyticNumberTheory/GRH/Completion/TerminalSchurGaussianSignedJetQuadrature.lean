import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedRadialQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedJetRows

/-! The local conjugated jet estimate is evaluated on the signed words of
the original quadrature. The positive majorant and the radial reference
use the same coordinates and independent evaluation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalAxisMajorant (dominates rows)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance)
open TerminalSchurGaussianGridRadialReference (radialDenominator radialData)
open TerminalSchurGaussianSignedNodes (axisSquareBody denominator)
open TerminalSchurGaussianSignedRadialQuadrature (data makeBody radialBody radial_at)
open TerminalSchurGaussianSignedJetRows (paddedSample padded_distance)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedProgram : PTm 9 :=
  let z := TerminalSchurGaussianSignedNodes.data (var 3) (var 0) (var 4) (var 5)
  paddedSample (var 1) (var 7*ap2 (sumF axisSquareBody) (var 2) z)
    (radialDenominator (var 6) (var 8) z)

abbrev paddedBody : PTm 2 := makeBody paddedProgram

theorem padded_at (p D M a C E c d w : PTm n) :
    let z := TerminalSchurGaussianSignedNodes.data M w a C
    Γ ⊢[PRAAx] inst2 paddedBody w (data p D M a C E c d) ≐
      paddedSample p (c*ap2 (sumF axisSquareBody) D z) (radialDenominator E d z) := by
  intro z
  have read : Γ ⊢[PRAAx] inst2 paddedBody w (data p D M a C E c d) ≐
      Syn.subst (Matrix.vecCons w ![p,D,M,a,C,E,c,d]) paddedProgram :=
    subst_pairVector_eq paddedProgram w ![p,D,M,a,C,E,c,d]
  simpa [paddedProgram,z] using read

/-- A local radius for the original conjugated jet and its named radial bound. -/
def nodeBound (v A B H D E z : PTm n) : Fm PTm n :=
  let R := ap2 (sumF axisSquareBody) D z
  let Q := denominator E z*denominator E z
  le one B ⋏ bounded v A B ⋏ realOrder constantF decayF (radiusPoint A B) (decayData R (H*Q))

ipra_subst nodeBound [GaussianEulerIntegrandName.decayData,GaussianGammaFiniteApproximantName.exponentialInputData,
  GaussianNameBounds.subst_U,one]

/-- Every original signed word must carry the conjugated-jet estimate
at its own squared radius. The jet and radius programs use a shared datum. -/
def hypotheses (f A B : PTm 2) (H D M a C E x : PTm n) : Fm PTm n :=
  let i : PTm (n+1) := var 0
  let z := TerminalSchurGaussianSignedNodes.data (Syn.shift M) i (Syn.shift a) (Syn.shift C)
  .all (lt i (Syn.shift (pw (two*M) D)) ⟶
    nodeBound (inst2 f i (Syn.shift x)) (inst2 A i (Syn.shift x)) (inst2 B i (Syn.shift x))
      (Syn.shift H) (Syn.shift D) (Syn.shift E) z)

private theorem denominator_positive (M w a C E : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) :
    let z := TerminalSchurGaussianSignedNodes.data M w a C
    Γ ⊢[PRAAx] le one (denominator E z) := by
  intro z
  have step := TerminalSchurGaussianSignedNodes.step_at (Γ := Γ) M w a C
  exact Common.one_le_mul E _ hE (le_congr (.eqRefl _) step.eqSymm hM)

theorem majorant_rows (f A B : PTm 2) (H J t r D M a C E x : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (bounds : Γ ⊢[PRAAx] hypotheses f A B H D M a C E x) :
    let p := precision H J t
    let U := unit p
    let V := scaleNumerator H p
    Γ ⊢[PRAAx] rows f paddedBody (pw (two*M) D) x (data r D M a C E (U*U) (V*V)) := by
  intro p U V
  unfold hypotheses at bounds
  unfold rows
  ipra_enter [inside] with [hH,hM,hE,bounds] using
    [p,U,V,TerminalSchurGaussianSignedRadialQuadrature.subst_data,TerminalSchurGaussianMassReserve.precision,
      TerminalSchurGaussianScale.scaleNumerator,GaussianCoefficientNameBounds.subst_unit]
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let z := TerminalSchurGaussianSignedNodes.data (s M) i (s a) (s C)
  let R := ap2 (sumF axisSquareBody) (s D) z
  let Q := denominator (s E) z*denominator (s E) z
  let v := inst2 f i (s x)
  let L := inst2 A i (s x)
  let K := inst2 B i (s x)
  let Δ := lt i (pw (two*s M) (s D)) :: Γ.map Fm.shift
  have drop (u : PTm n) : Syn.subst (Syn.inst i)
      (Syn.subst (Syn.up (fun k : Fin n => var k.succ)) (Syn.subst (fun k : Fin n => var k.succ) u)) = s u :=
    (congrArg (Syn.subst (Syn.inst i)) (Syn.subst_up_shift (fun k : Fin n => var k.succ) u)).trans
      (Syn.subst_inst_shift i (s u))
  have rowCert : Δ ⊢[PRAAx] nodeBound v L K (s H) (s D) (s E) z := by
    ipra_elim bounds at i with [inside] using [Δ,i,v,L,K,s,z,subst_nodeBound,
      TerminalSchurGaussianSignedNodes.subst_data,subst_inst2,Syn.shift,drop]

  have den := denominator_positive (s M) i (s a) (s C) (s E) hM hE
  have hQ : Δ ⊢[PRAAx] le one Q := Common.one_le_mul _ _ den den
  let p' := precision (s H) (s J) (s t)
  let U' := unit p'
  let V' := scaleNumerator (s H) p'
  have dom := TerminalSchurGaussianSignedJetRows.dominated (s H) (s J) (s t) R Q (s r) v L K hH hQ
    rowCert.andE₁ rowCert.andE₂.andE₁ rowCert.andE₂.andE₂
  have read := padded_at (Γ := Δ) (s r) (s D) (s M) (s a) (s C) (s E) (U'*U') (V'*V') i
  exact GaussianRationalAxisMajorant.dominates_congr (.eqRefl _) read.eqSymm dom

theorem padded_rows_distance (r D M a C E c d : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hd : Γ ⊢[PRAAx] le one d) :
    let x := data r D M a C E c d
    Γ ⊢[PRAAx] termsDistance paddedBody radialBody (pw (two*M) D) x x (num 5) (unit r) := by
  intro x
  unfold termsDistance
  ipra_enter [_inside] with [hM,hE,hd] using [x,TerminalSchurGaussianSignedRadialQuadrature.subst_data,
    GaussianCoefficientNameBounds.subst_unit]
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let z := TerminalSchurGaussianSignedNodes.data (s M) i (s a) (s C)
  let R := s c*ap2 (sumF axisSquareBody) (s D) z
  let B := radialDenominator (s E) (s d) z
  have den := denominator_positive (s M) i (s a) (s C) (s E) hM hE
  have hden : _ ⊢[PRAAx] le one B := Common.one_le_mul (s d) _ hd (Common.one_le_mul _ _ den den)
  have near := padded_distance (s r) R B hden
  exact distance_congr (padded_at (s r) (s D) (s M) (s a) (s C) (s E) (s c) (s d) i).eqSymm
    (radial_at (s r) (s D) (s M) (s a) (s C) (s E) (s c) (s d) i).eqSymm (.eqRefl _) (.eqRefl _) near

#print axioms majorant_rows
#print axioms padded_rows_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetQuadrature
