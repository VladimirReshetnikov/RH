import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFrameData

/-! # Comparing the jet for a lifted cyclotomic Fourier frame

Use all H powers with multiplicity H. The entry scale is the inverse
of Hk and the common weight is Hk². Retain those lifts when reading
the top coefficient. The comparison needs the branch equations and
the rational coefficient tests, but no choice of a lift of the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open WordPacket (truncatedPacket projectionData)
open Primes (prime)
open MinorSubst (degreeWord volume)
open ExponentialScales (scales)
open TerminalModelNumerals (Generated)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelGuard (theory)

variable {M : PRAModel} {x : M.V}

/-- The curve equations are independent of the choice of the linear form. -/
def frameCurve (s : CurveBranch) (v : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (f : PTm 2) (d D I c u Cc Xc r h w : PTm 1) : Prop :=
  let F := D*c
  let G := I*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let A := fieldSequence v.p c N
  let R := towerRelation v d F N A D U
  let X := towerParameter v d F N A D c zero U
  let J := truncatedPacket v.p c (polynomial v.p c) N I
  correctionOrder f (pw v.p (d+d)) F w ∈ Ω ∧
    reducedCorrection (composeBody projectBody packedEvalBody) f s v.p G J zero
      (projectionData v.p F G J zero) d Cc Xc w ∈ Ω ∧
    slopeRows f v.p (d+d) F R zero X d r h (s.period v.p) w ∈ Ω ∧
    seriesTest s Ω v.p (d+d) F R zero d (curveSeries v.p (d+d) F R zero X d r h)

/-- Compare a top coefficient at the actual Fourier matrix, using the
same lift and scalar in the source and in the rational block. -/
def frameTop (v : FamilyNetwork 1) (b d D c u H k Cr r h j y : PTm 1) : Fm PTm 1 :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let A := fieldSequence v.p c N
  let R := towerRelation v d F N A D U
  let X := towerParameter v d F N A D c zero U
  let L := volume v.Q b v.m
  let q := pw v.p (d+d)
  let P := towerFrameForms v.p d c N D U H v.Q b v.m H k
  let Y := curveProgram (matrixProgram q F R zero d L P) v.p (d+d) F R zero X d L r h (var 0)
  entry (residualProduct Y q F R zero v.p d L Cr ((b*v.m)*H)
      (fourierWeights H b v.m (H*(k*k))) (var 0)) (FiniteSeries.wordIndex d L j d) ≐
    blockCoefficient v.p (d+d) F R zero X U d (quo d D) (rem d D) y

theorem comparison_of_fourier_frame (s : CurveBranch) (a v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2) (b d D I C c u H k Cc Xc Cr r h w : PTm 1)
    (hv : v = curveNetwork s a H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hs : scales v.p D I C ∈ theory M x) (cut : le I D ∈ theory M x)
    (hc : le two c ∈ theory M x) (hu : neg (dvd v.p u) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (hH : neg (dvd v.p H) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (curve : le one d ∈ theory M x → frameCurve s v (theory M x) f d D I c u Cc Xc r h w)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : le one d ∈ theory M x → ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      frameTop v b d D c u H k Cr r h j (inst2 Gt j (var 0)) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have hD : le one D ∈ theory M x := by
    ipra_derive [hs]
    exact hs.andE₁
  refine comparison_of_positive Gt hp hD ints ?_
  intro hd
  let F := D*c
  let G := I*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let V := towerScalarUnit v d F (ModularArithmetic.primePowerInverse v.p (d+d) u)
  let P := towerFrameForms v.p d c N D U H v.Q b v.m H k
  obtain ⟨hI,width,hG,hF,hcN⟩ := frame_dimensions hp hs cut hc
  have size : lt (succ F) N ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  have inv := frame_inverse_pair N hp hd hF hu
  have lift := lifted_tower_forms (U := U) (V := V) v.Q b v.m hp hd hc hI cut width size inv hdiv hH hk
  obtain ⟨low,red,slopes,test⟩ := curve hd
  refine comparison_of_matched_rows s a v gen f Gt b F G N D I C (monus D I) c zero zero U V d
    zero c H H H k Cc Xc Cr r h P w hv hs hp valid hF ?_ size hG ?_ ?_ hcN hI hc width inv
    hdiv ?_ hH hk low lift red hD slopes test ints (top hd)
  · ipra_derive []
    exact .eqRefl _
  · ipra_derive []
    exact .eqRefl _
  · ipra_derive [cut]
    exact (eq_add_of_le cut).eqSymm
  · ipra_derive []
    exact .eqRefl _

#print axioms comparison_of_fourier_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
