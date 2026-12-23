import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedSource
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

/-- The same residual product is used for scalar and projected coefficients. -/
def frameProduct (v : FamilyNetwork 1) (b d D c u H k Cr r h : PTm 1) :=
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
  residualProduct Y q F R zero v.p d L Cr ((b*v.m)*H)
    (fourierWeights H b v.m (H*(k*k))) (var 0)

def frameEntry (v : FamilyNetwork 1) (b d D c u H k Cr r h j : PTm 1) :=
  entry (frameProduct v b d D c u H k Cr r h) (FiniteSeries.wordIndex d (volume v.Q b v.m) j d)

def frameTop (v : FamilyNetwork 1) (b d D c u H k Cr r h j y : PTm 1) : Fm PTm 1 :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let A := fieldSequence v.p c N
  let R := towerRelation v d F N A D U
  let X := towerParameter v d F N A D c zero U
  frameEntry v b d D c u H k Cr r h j ≐
    blockCoefficient v.p (d+d) F R zero X U d (quo d D) (rem d D) y

/-- The multiplier and the coordinate are fixed across all words. -/
def frameProjection (v : FamilyNetwork 1) (b d D c u H k Cr r h A l t j y : PTm 1) :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let V := towerScalarUnit v d F (ModularArithmetic.primePowerInverse v.p (d+d) u)
  let f := fieldSequence v.p c N
  let R := towerRelation v d F N f D U
  let X := towerParameter v d F N f D c zero U
  let q := pw v.p (d+d)
  projectedRead v.p D d F R zero X A l t y (monicMul q F R zero (degreeFactor q F R zero X V D d)
    (frameEntry v b d D c u H k Cr r h j))

section

variable (s : CurveBranch) (a v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2) (b d D I C c u H k Cc Xc Cr r h w : PTm 1)
    (hv : v = curveNetwork s a H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hs : scales v.p D I C ∈ theory M x) (cut : le I D ∈ theory M x)
    (hc : le two c ∈ theory M x) (hu : neg (dvd v.p u) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (hH : neg (dvd v.p H) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)

include gen hv hp valid hs cut hc hu hdiv hH hk

theorem source_of_fourier_frame (hd : le one d ∈ theory M x)
    (curve : frameCurve s v (theory M x) f d D I c u Cc Xc r h w) :
    let F := D*c
    let N := succ (succ F)
    let U := towerScalarUnit v d F u
    let V := towerScalarUnit v d F (ModularArithmetic.primePowerInverse v.p (d+d) u)
    v.permutation ∈ theory M x ∧
      towerSourceData v (theory M x) b F (I*c) N (fieldSequence v.p c N) D I (monus D I) c
        zero zero U V d (frameProduct v b d D c u H k Cr r h) := by
  intro F N U V
  have hD := ipra_fact [hs] => hs.andE₁
  have perm : v.permutation ∈ theory M x := by
    subst hv
    ipra_derive [hp,hH]
    exact (cyclotomic_routes (curveEdges s a d) H H H hp (.eqRefl _) hH).andE₁
  refine ⟨perm,?_⟩
  let G := I*c
  let P := towerFrameForms v.p d c N D U H v.Q b v.m H k
  obtain ⟨hI,width,hG,hF,hcN⟩ := frame_dimensions hp hs cut hc
  have size : lt (succ F) N ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  have inv := frame_inverse_pair N hp hd hF hu
  have lift := lifted_tower_forms (U := U) (V := V) v.Q b v.m hp hd hc hI cut width size inv hdiv hH hk
  obtain ⟨low,red,slopes,test⟩ := curve
  refine tower_source_of_matched_rows s a v gen f b F G N D I (monus D I) c zero zero U V d
    zero c H H H k Cc Xc Cr r h P w hv hp valid hF ?_ size hG ?_ ?_ hcN hI hc width inv
    hdiv ?_ hH hk low lift red hD slopes test hd
  · ipra_derive []
    exact .eqRefl _
  · ipra_derive []
    exact .eqRefl _
  · ipra_derive [cut]
    exact (eq_add_of_le cut).eqSymm
  · ipra_derive []
    exact .eqRefl _

theorem comparison_of_fourier_frame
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
  obtain ⟨perm,src⟩ := source_of_fourier_frame s a v gen f b d D I C c u H k Cc Xc Cr r h w
    hv hp valid hs cut hc hu hdiv hH hk hd (curve hd)
  obtain ⟨_,_,_,hF,hcN⟩ := frame_dimensions hp hs cut hc
  have inv := frame_inverse_pair (v := v) (u := u) (D := D) (c := c) N hp hd hF hu
  have size : lt (succ F) N ∈ theory M x := by ipra_derive []; exact le_refl _
  have width : (D*c ≐ F) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  have jet := tower_projected_jet_of_source v b F G N D I (monus D I) c zero zero U V d
    (frameProduct v b d D c u H k Cr r h) Gt hp hF width size hcN inv hD (fun _ => src)
    ints (top hd)
  exact comparison_of_tower_jet v gen b D I C d Gt hp perm hs jet

theorem finite_of_projected_frame (A l t : PTm 1)
    (hd : le one d ∈ theory M x) (hl : lt l (D*c) ∈ theory M x)
    (ht : le one t ∈ theory M x) (unit : neg (dvd v.p t) ∈ theory M x)
    (curve : frameCurve s v (theory M x) f d D I c u Cc Xc r h w)
    (rows : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      frameProjection v b d D c u H k Cr r h A l t j (inst2 Gt j (var 0)) ∈ theory M x) :
    finiteSource v (theory M x) b D d Gt := by
  obtain ⟨perm,W,Λ,P,proj,src⟩ := source_of_fourier_frame s a v gen f b d D I C c u H k Cc Xc Cr r h w
    hv hp valid hs cut hc hu hdiv hH hk hd curve
  exact finite_of_projected_tower v gen b (D*c) (I*c) _ _ D I (monus D I) c C zero zero _ _ d
    W Λ P (frameProduct v b d D c u H k Cr r h) A l t Gt hp perm hd hs proj src hl ht unit rows

end

#print axioms source_of_fourier_frame
#print axioms comparison_of_fourier_frame
#print axioms finite_of_projected_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
