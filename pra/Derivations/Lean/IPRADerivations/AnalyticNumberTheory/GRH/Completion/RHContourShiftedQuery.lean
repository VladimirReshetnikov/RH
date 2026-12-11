import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverNearest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPayment

/-! Every point on the displaced seed disk is an admissible right-strip
vertex. A fixed denominator suffices after rounding both coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftedQuery

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code normSq add scale)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianFieldTactics (qadd_represents_cross)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical_unique ofGaussian_represents qadd qadd_canonical represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_to_cleared distanceBounded)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_scale im_scale)
open GridCoverNearest (floor_bounds)
open GridCoverVertex (signed_distance signedVertex)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RationalIntegerNormalization (normalize subst_normalize)
open RetainedHorizontalContourGeometry (centered)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)
open TwistThetaOrdinaryDirichletPayment (square_le_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def denominator (F v : PTm n) := num 8*F*rawDen v

def abscissa (F v : PTm n) :=
  let a := re (rawGaussian v)
  monus (two*denominator F v+rawDen v+(num 8*F)*a.pos) ((num 8*F)*a.neg)

def ordinate (F v : PTm n) :=
  let a := im (rawGaussian v)
  monus (denominator F v+(num 8*F)*a.pos) ((num 8*F)*a.neg)

private theorem scaled_abs (E v : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hv : Γ ⊢[PRAAx] bounded v one E) :
    Γ ⊢[PRAAx] le (E*zabs (re (rawGaussian v))) (rawDen v) ⋏
      le (E*zabs (im (rawGaussian v))) (rawDen v) := by
  let c := rawGaussian v
  let D := rawDen v
  let x := zabs (re c)
  let y := zabs (im c)
  have hD := raw_den_positive (Γ := Γ) v
  have q := bounded_to_cleared v c D one E hD hE (raw_represents v) hv
  have r : Γ ⊢[PRAAx] le (x*x) (normSq c) := le_add_right _ _
  have i : Γ ⊢[PRAAx] le (y*y) (normSq c) := le_add_left _ _
  exact .andI
    (square_le_reflect (E*x) D (le_congr (by ipra_ring) (by ipra_ring) (le_trans (mul_le_mul_left (E*E) r) q)))
    (square_le_reflect (E*y) D (le_congr (by ipra_ring) (by ipra_ring) (le_trans (mul_le_mul_left (E*E) i) q)))

private theorem signed_order (E D : PTm n) (c : ZT n)
    (h : Γ ⊢[PRAAx] le (E*zabs c) D) :
    Γ ⊢[PRAAx] le (E*c.pos) (D+E*c.neg) ⋏ le (E*c.neg) (D+E*c.pos) := by
  have up := mul_le_mul_left E (le_add_ad (Γ := Γ) c.pos c.neg)
  have down := mul_le_mul_left E (le_add_ad (Γ := Γ) c.neg c.pos)
  have swap : Γ ⊢[PRAAx] LeanProofs.IPRA.Probability.Variance.ad c.neg c.pos ≐ zabs c := add_comm _ _
  have down' := le_congr (.eqRefl _) (congrMul (.eqRefl E) (congrAdd (.eqRefl _) swap)) down
  exact .andI (by ipra_le! with [up,h]) (by ipra_le! with [down',h])

theorem exact_vertex (J F v : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) :
    let b := denominator F v
    let a := abscissa F v
    let j := ordinate F v
    Γ ⊢[PRAAx] (qadd (rightCentre J F) v ≐ centeredVertex J b one a j) ⋏
      le one b ⋏ le (two*b) a ⋏ le (two*a) (num 5*b) ⋏ le j (two*b) := by
  intro b a j
  let E := num 8*F
  let D := rawDen v
  let r := re (rawGaussian v)
  let i := im (rawGaussian v)
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hF] using [E]
  have h₁₆ : Γ ⊢[PRAAx] le one (num 16*F) := by ipra_pos with [hF]
  have hD := raw_den_positive (Γ := Γ) v
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_mul _ _ hE hD
  have radiusFit : Γ ⊢[PRAAx] le (one*E) (one*(num 16*F)) :=
    mul_le_mul_left one (mul_le_mul_right F (by ipra_le!))
  have small := bounded_radius_mono v one (num 16*F) one E h₁₆ hE radiusFit hv
  ipra_rcases scaled_abs E v hE small as ⟨hr,hi⟩
  ipra_rcases signed_order E D r hr as ⟨rUp,rDown⟩
  ipra_rcases signed_order E D i hi as ⟨iUp,iDown⟩
  have db : Γ ⊢[PRAAx] le (num 4*D) b :=
    mul_le_mul_right D (by ipra_le! with [hF] using [E])
  have er : Γ ⊢[PRAAx] two*b+D+E*r.pos ≐ E*r.neg+a :=
    eq_add_of_le (by ipra_le! with [rDown])
  have ei : Γ ⊢[PRAAx] b+E*i.pos ≐ E*i.neg+j :=
    eq_add_of_le (by ipra_le! with [iDown,db])
  let c := code (⟨two*E+one,E*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)
  have centre : Γ ⊢[PRAAx] rightCentre J F ≐ centered J (two*E+one) E zero zero := by
    ipra_gauss_eq with [hE] using [rightCentre,base,E,centered,radiusPoint,radiusNumerator]
  have rep := qadd_represents_cross hE hD
    (represents_congr centre.eqSymm (GaussianRootAlgebra.equal_refl c) (.eqRefl E)
      (ofGaussian_represents c E hE)) (raw_represents v)
  have enc : Γ ⊢[PRAAx] equal
      (add (scale D c) (scale E (rawGaussian v))) (vertexNumerator J b one a j) := by
    apply equal_of_values
    · simp only [c, vertexNumerator, re_add, re_scale, eval_re_code]
      simp only [ZT.toZ]
      have eq := natEq er
      dsimp only [b,denominator,E,D] at eq ⊢
      ipra_simps
      linear_combination eq
    · simp only [c, vertexNumerator, im_add, im_scale, eval_im_code]
      simp only [ZT.toZ]
      have eq := natEq ei
      ipra_simps
      linear_combination eq
  have point := canonical_unique _ _ _ b (qadd_canonical _ _)
    (GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hb)
      (RationalNormalForm.normalize_well_formed _ _ hb)) hb
    (represents_congr (.eqRefl _) enc (.eqRefl _) rep)
    (centered_vertex_represents J b one a j hb)
  exact .andI point (.andI hb (.andI (by ipra_le! with [rDown,er])
    (.andI (by ipra_le! with [rUp,db,er]) (by ipra_le! with [iUp,db,ei]))))

def roundedColumn (b F v : PTm n) := succ (quo (b*abscissa F v) (denominator F v))
def roundedRow (b F v : PTm n) := quo (b*ordinate F v) (denominator F v)

/-- The rounded query uses the same chosen denominator for all points
on the shifted disk, even when their original codes have large denominators. -/
theorem rounded_vertex (J b F v : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] le two b) (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) :
    let a := roundedColumn b F v
    let j := roundedRow b F v
    Γ ⊢[PRAAx] le (two*b) a ⋏ le a (num 3*b) ⋏ le j (two*b) ⋏
      distanceBounded (qadd (rightCentre J F) v) (centeredVertex J b one a j) two b := by
  intro a j
  let D := denominator F v
  let x := abscissa F v
  let y := ordinate F v
  ipra_rcases exact_vertex J F v hF hv as ⟨point,hD,lo,hi,vert⟩
  have hb₁ := le_trans Common.one_le_two hb
  have hDpos := Common.pos_of_one_le hD
  have aLo : Γ ⊢[PRAAx] le (b*x) (D*a) := le_of_lt (Division.lt_mul_succ_quo hDpos)
  have aHi : Γ ⊢[PRAAx] le (D*a) (b*x+D) := by
    dsimp only [a,roundedColumn]
    ipra_le! with [Division.mul_quo_le (x := b*x) hDpos]
  ipra_rcases floor_bounds (b*y) D hD as ⟨jLo,jHi⟩
  have jLower : Γ ⊢[PRAAx] le (D*j) (b*y) := jLo
  have jUpper : Γ ⊢[PRAAx] le (b*y) (D*j+D) := jHi
  have read (S az jz : PTm n) :
      Γ ⊢[PRAAx] signedVertex J S az jz S ≐ centeredVertex J S one az jz := by
    unfold signedVertex centeredVertex
    refine congrPairT (.eqRefl _) ?_
    ipra_congr (normalize (⟨var 0,var 1⟩ : ZT 3) (var 2) : PTm 3)
      with [.eqRefl jz,(Common.mul_one_right S).eqSymm,.eqRefl S] using [subst_normalize,ZT.subst]
  have near := signed_distance J D b x y D a j b hD hb₁ aLo aHi (by ipra_le sl jUpper)
    (by ipra_le sl jLower + 𝔞 D)
  have first : Γ ⊢[PRAAx] le (two*b) a := Common.mul_cancel_le hD (by ipra_le sl aLo + 𝔞 b*sl lo)
  refine .andI first (.andI (Common.mul_cancel_le hD ?_) (.andI (Common.mul_cancel_le hD ?_)
    (distance_congr ((read D x y).eqTrans point.eqSymm) (read b a j) (.eqRefl _) (.eqRefl _) near)))
  · have q := mul_le_mul_left b hi
    have slack := mul_le_mul_left D hb
    apply Common.mul_cancel_le Common.one_le_two
    ipra_le 2*sl aHi + sl q + sl slack
  · ipra_le sl jLower + 𝔞 b*sl vert

#print axioms exact_vertex
#print axioms rounded_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftedQuery
