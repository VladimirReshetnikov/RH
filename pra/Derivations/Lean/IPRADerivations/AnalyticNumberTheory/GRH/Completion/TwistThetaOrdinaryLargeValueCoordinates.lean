import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedWideVertexAgreement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Locate the finite large-value search point in a report chart,
preserving its original physical ordinate and the active real cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLargeValueCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (chart_readback imaginaryPositive imaginaryNegative realNumerator)
open CountedDiskPrincipalPhysicalCoordinates (chart_height row row_coordinates)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianRationalHorner (qadd qmul positive_product canonical_unique ofGaussian_canonical
  ofGaussian_represents represents_congr)
open GaussianRationalL1 (rawDen)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate displacement ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)
open RHLargeValueMargin (marginPoint)
open RHLargeValueSearch (foundPoint found_on_segment walkCount walkIndex walk_count_positive)

variable {n : ℕ} {Γ : List (Fm PTm (n+1))}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def reportPoint (q J K L S H j u τ : PTm (n+1)) : PTm (n+1) :=
  qadd (foundPoint q J L S H j u τ)
    (qsub (radiusPoint (anchor J) one) (radiusPoint (anchor K) one))

/-- The exact finite large-value point, after a change of Taylor
center, has the physical ordinate of the original chart node. Its
abscissa remains above the first column of the mesh with parameter 2L. -/
theorem large_value_report_coordinates (q J K L S H j u τ : PTm (n+1))
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one) (hτ : Γ ⊢[PRAAx] le one τ)
    (live : Γ ⊢[PRAAx] lt (walkIndex q J L S H j u τ) (walkCount q J H τ)) :
    let z := chartPoint (vertexCenter J S H j) u
    let D := rawDen z
    let a := realNumerator (anchor J) z
    let N := walkCount q J H τ
    let i := walkIndex q J L S H j u τ
    let E := N*D
    let C := monus N i*D+i*a
    let P := N*imaginaryPositive z
    let B := N*imaginaryNegative z
    (Γ ⊢[PRAAx] le ((num 512*L+num 33)*D) ((num 1024*L)*a)) →
    (Γ ⊢[PRAAx] le a D) →
    (Γ ⊢[PRAAx] (reportPoint q J K L S H j u τ ≐ centeredQuery K C E P B E) ⋏
      le one E ⋏ le ((num 8*(two*L)+one)*E) ((num 16*(two*L))*C) ⋏ le C E ⋏
      le P (E*(H+num 4)+B) ⋏ le B (E*(H+num 4)+P)) := by
  intro z D a N i E C P B active right
  let p := imaginaryPositive z
  let b := imaginaryNegative z
  let m := marginPoint J H z
  let r := row D (H+num 4) p b
  let remain := monus N i
  have hD : Γ ⊢[PRAAx] le one D := (chart_readback J S H j u hS hH hj hu).andE₁
  have hN := walk_count_positive q J H τ hτ
  have hE : Γ ⊢[PRAAx] le one E := positive_product N D hN hD
  have split : Γ ⊢[PRAAx] N ≐ i+remain := eq_add_of_le (le_of_lt live)
  have box := chart_height J S H j u hS hH hj hu
  have rowRead : Γ ⊢[PRAAx] D*(H+num 4)+p ≐ b+r := (row_coordinates D (H+num 4) p b box).andE₂.andE₁
  have chart := (chart_readback J S H j u hS hH hj hu).andE₂.andE₂
  have mRead : Γ ⊢[PRAAx] centeredQuery J D D p b D ≐ m := by
    have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexPhase.numerator p b)
        (ComplexPhase.numerator r (D*(H+num 4))) := by
      apply equal_of_values
      · simp only [ComplexPhase.numerator,eval_re_code]
      · simp only [ComplexPhase.numerator,eval_im_code]
        simp only [ZT.toZ]
        have eqRow := natEq rowRead
        ipra_simps
        linear_combination eqRow
    have imag : Γ ⊢[PRAAx] ordinate p b D ≐ ordinate r (D*(H+num 4)) D :=
      canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) (ofGaussian_canonical _ _ hD) hD
        (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents _ _ hD))
        (ofGaussian_represents _ _ hD)
    have args : Γ ⊢[PRAAx] centeredQuery J D D p b D ≐ centeredQuery J D D r (D*(H+num 4)) D :=
      qsub_congr (qadd_congr (.eqRefl _) imag) (.eqRefl _)
    exact args.eqTrans (query_eq_vertex J D (H+num 4) D r hD)
  have shift : Γ ⊢[PRAAx] reportPoint q J K L S H j u τ ≐
      qadd (qadd (centeredQuery J D D p b D) (qmul (radiusPoint i N)
        (qsub (centeredQuery J a D p b D) (centeredQuery J D D p b D))))
        (qsub (radiusPoint (anchor J) one) (radiusPoint (anchor K) one)) := by
    have walk := (found_on_segment q J L S H j u τ hτ).eqTrans
      (qmul_congr (.eqRefl _) (qsub_congr chart.eqSymm mRead.eqSymm))
    exact qadd_congr (qadd_congr mRead.eqSymm walk) (.eqRefl _)
  have algebra : Γ ⊢[PRAAx] qadd (qadd (centeredQuery J D D p b D) (qmul (radiusPoint i N)
        (qsub (centeredQuery J a D p b D) (centeredQuery J D D p b D))))
        (qsub (radiusPoint (anchor J) one) (radiusPoint (anchor K) one)) ≐
      centeredQuery K C E P B E := by
    ipra_gauss_eq with [hD,hN,hE,split] using [C,E,P,B,p,b,centeredQuery,displacement,coordinate,ordinate,
      weightCoordinate,ComplexPhase.numerator,radiusPoint,radiusNumerator]
  let t := two*L
  have cutAtNode : Γ ⊢[PRAAx] le ((num 8*t+one)*D) ((num 16*t)*a) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 32 : PTm (n+1)) by ipra_le!)
    dsimp only [t]
    ipra_le sl active + sl (zero_le D) using ring
  have cutAtOne : Γ ⊢[PRAAx] le ((num 8*t+one)*D) ((num 16*t)*D) := by
    apply mul_le_mul_right D
    dsimp only [t]
    ipra_le sl hL + 15*sl (zero_le L) using ring
  have tick := natEq split
  have cut : Γ ⊢[PRAAx] le ((num 8*t+one)*E) ((num 16*t)*C) := by
    have weighted := add_le_add₂ (mul_le_mul_left remain cutAtOne) (mul_le_mul_left i cutAtNode)
    have remainRead := (add_comm remain i).eqTrans split.eqSymm
    have leftEq : Γ ⊢[PRAAx] remain*((num 8*t+one)*D)+i*((num 8*t+one)*D) ≐ (num 8*t+one)*E :=
      (by ipra_ring : Γ ⊢[PRAAx] remain*((num 8*t+one)*D)+i*((num 8*t+one)*D) ≐ (remain+i)*((num 8*t+one)*D)).eqTrans
        ((congrMul remainRead (.eqRefl _)).eqTrans (by dsimp only [E]; ipra_ring))
    exact le_congr leftEq (by dsimp only [C,remain]; ipra_ring) weighted
  have range : Γ ⊢[PRAAx] le C E := by
    ipra_le 𝔞 i*sl right using
      dsimp only [C,E,remain]
      ipra_simps
      linear_combination 𝔞 D*tick
  have boundP : Γ ⊢[PRAAx] le p (D*(H+num 4)+b) := by
    exact le_trans (Common.le_add_monus _ _) (le_congr (.eqRefl _) (add_comm _ _)
      (add_le_add_left b (le_trans (le_add_right _ _) box)))
  have boundB : Γ ⊢[PRAAx] le b (D*(H+num 4)+p) := by
    exact le_trans (Common.le_add_monus _ _) (le_congr (.eqRefl _) (add_comm _ _)
      (add_le_add_left p (le_trans (le_add_left _ _) box)))
  have upper : Γ ⊢[PRAAx] le P (E*(H+num 4)+B) := by
    exact le_congr (.eqRefl _) (by dsimp only [E,B,b]; ipra_ring) (mul_le_mul_left N boundP)
  have lower : Γ ⊢[PRAAx] le B (E*(H+num 4)+P) := by
    exact le_congr (.eqRefl _) (by dsimp only [E,P,p]; ipra_ring) (mul_le_mul_left N boundB)
  exact .andI (shift.eqTrans algebra) (.andI hE (.andI cut (.andI range (.andI upper lower))))

#print axioms large_value_report_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLargeValueCoordinates
