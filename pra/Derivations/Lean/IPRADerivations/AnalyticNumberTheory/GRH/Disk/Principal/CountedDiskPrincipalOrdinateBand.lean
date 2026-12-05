import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalPrescribedOrdinateCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPoleCollar

/-! The original counted principal Dirichlet comparator has a positive
margin at actual chart nodes close to a nonzero ordinate center. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalOrdinateBand

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (canonical canonical_pair positive_product evaluate)
open GaussianRationalMetric (bounded bounded_of_cleared distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalReciprocal (bound_congr)
open RationalNormalForm (normalize_well_formed)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_eq_square anchor_positive)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (eligible_node_comparison raw_floor_from_source)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRightUniformDerivative (innerNumerator valueCap scheduled_distance)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorSplit (source)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRawPoleSample (lower_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def width (q J H R : PTm n) := (num 8*denominator q J H R)*succ (valueCap q J)

private theorem four_le_eight (J : PTm n) : Γ ⊢[PRAAx] le (num 4) (num 8*anchor J) :=
  le_trans (le_of_eq_add (d := num 4) (by ipra_ring))
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) (anchor_positive J)))

/-- At abscissa one the actual chart norm leaves a half-unit gap.
This pays the radius needed by the uniform Lipschitz bound. -/
theorem center_radius_extended (J S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S H S j) (monus (num 8*anchor J) (num 4)) (num 8) := by
  let A := anchor J
  let X := monus A one
  let V := J+num 12
  let B := monus (num 8*A) (num 4)
  let Y := S*H
  let Z := code (ZT.ofNat zero) ⟨j,Y⟩
  have ex := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  have eb := natEq (eq_add_of_le (four_le_eight (Γ := Γ) J))
  have ea := natEq (anchor_eq_square (Γ := Γ) J)
  have hV : Γ ⊢[PRAAx] le one V := le_trans (Common.one_le_succ _) (le_add_left (num 12) J)
  have hh : Γ ⊢[PRAAx] le H V := hH
  have sq := Common.mul_le_mul hh hh
  have vp := positive_product V V hV hV
  have grow : Γ ⊢[PRAAx] le (H*H) X := by
    ipra_le sl sq + 1022*sl (zero_le (V*V)) + sl vp using
      try dsimp only [V,X,A]
      try ipra_simps
      linear_combination ea-ex
  have diff : Γ ⊢[PRAAx] B ≐ num 8*X+num 4 := by
    apply deriveNat
    dsimp only [B,A,X]
    ipra_simps
    linear_combination 8*ex-eb
  have imag : Γ ⊢[PRAAx] le (normSq Z) (Y*Y) := by
    ipra_le 𝔞 j*sl hj using
      simp only [Z,normSq_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [Y]
      ipra_simps
      ring
  have en : Γ ⊢[PRAAx] normSq (vertexNumerator J S H S j) ≐ (S*X)*(S*X)+normSq Z := by
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator,Z,normSq_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    dsimp only [X,A,Y] at ex ⊢
    ipra_simps
    rw [ex]
    ring
  apply bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 7)) (centered_vertex_represents J S H S j hS)
  have er := natEq diff
  have eN := natEq en
  have g := mul_le_mul_right (S*S) grow
  ipra_le 64*sl g+64*sl imag+16*sl (zero_le (S*S)) using
    try ipra_simps
    try dsimp only [A,B] at er
    rw [er,eN]
    try dsimp only [Y]
    try ipra_simps
    ring

theorem center_radius (J S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S H S j) (monus (num 8*anchor J) (num 4)) (num 8) :=
  center_radius_extended J S H j hS hj (le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring)))

private theorem width_eight (q J H R : PTm n) : Γ ⊢[PRAAx] le (num 8) (width q J H R) := by
  let E := denominator q J H R
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have a := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) hE)
  exact le_trans a (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8*E) (Common.one_le_succ _)))

/-- The exact prescribed polynomial has a three-over-E lower bound at
any canonical point in the effective neighborhood of the ordinate center. -/
theorem stored_lower_extended (q J L S H j R z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (hn : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*denominator q J H R) (unit (prescribedStage q J L)))
    (cz : Γ ⊢[PRAAx] canonical z) (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J S H S j) one (width q J H R)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z) (num 3) (denominator q J H R) := by
  let E := denominator q J H R
  let D := width q J H R
  let V := valueCap q J
  let w := centeredVertex J S H S j
  let k := succ (reportSplitStage q J L)
  let A := anchor J
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ _
  have hd := width_eight (Γ := Γ) q J H R
  have hD := le_trans h8 hd
  have small := distance_radius_mono_den h8 hd near
  have wr := center_radius_extended J S H j hS hj hH
  have room : Γ ⊢[PRAAx] one+monus (num 8*A) (num 4) ≐ innerNumerator J := by
    have e4 := natEq (eq_add_of_le (four_le_eight (Γ := Γ) J))
    have e3 := natEq (eq_add_of_le (PrincipalTaylorActiveRadius.three_le_eight_anchor (Γ := Γ) J))
    apply deriveNat
    dsimp only [A,innerNumerator]
    ipra_simps
    linear_combination e3-e4
  have inside := bound_congr (.eqRefl z) room (.eqRefl _) (norm_from_distance_same h8 small wr)
  have inW := PrincipalTaylorActiveRadius.centered_vertex_three_eighths_gap_extended J S H S j hS
    (le_of_eq_add (d := S) (by ipra_ring)) (le_of_eq_add (d := num 3*S) (by ipra_ring))
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj) hH
  have cw : Γ ⊢[PRAAx] canonical w := canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have move := scheduled_distance q J k z w D hq inside inW cz cw hD (distance_symmetric _ _ _ _ hD near)
  have payMove : Γ ⊢[PRAAx] le (V*E) (one*D) := by
    dsimp only [D,width,V,E]
    ipra_le 7*sl (zero_le (valueCap q J*denominator q J H R))+8*sl (zero_le (denominator q J H R))
  have ref := PrincipalPrescribedOrdinateCenter.center_lower_extended q J L H S j R hq hL hS hR hj hH hn pay
  apply lower_after_error _ _ (num 3) one E (le_refl one) hE _ (distance_radius_mono _ _ _ _ one E hD hE payMove move)
  exact lower_congr (source_value q J L w).eqSymm (by ipra_ring) (.eqRefl _) ref

theorem stored_lower (q J L S H j R z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hn : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*denominator q J H R) (unit (prescribedStage q J L)))
    (cz : Γ ⊢[PRAAx] canonical z) (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J S H S j) one (width q J H R)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z) (num 3) (denominator q J H R) :=
  stored_lower_extended q J L S H j R z hq hL hS hR hj (le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring))) hn pay cz near

theorem original_payment (q J L H R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*denominator q J H R) (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] le (denominator q J H R) (unit (meshExponent q J L+two)) := by
  let m := majorantBits q J
  let g := GaussianRootSchedule.binaryLength (num 128*L)
  let E := denominator q J H R
  have hc : Γ ⊢[PRAAx] le one (PrincipalPrescribedCofinalComparison.cost q J) :=
    le_trans (Common.one_le_succ (num 6)) (le_trans (le_add_left _ _) (le_add_left _ _))
  have ek := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right E hc)) pay
  have hm : Γ ⊢[PRAAx] le one m := le_trans (Common.one_le_succ (num 17)) (majorant_caps q J hq).andE₁
  have grow : Γ ⊢[PRAAx] le (m*(num 13+num 11*g)+num 4) (m*(num 13+num 11*(g+num 5))+two) := by
    ipra_le 55*sl hm+53
  exact le_trans ek (unit_monotone (le_congr (prescribed_stage_eq q J L).eqSymm (.eqRefl _) grow))

/-- At an eligible signed mesh node within the paid off-axis collar,
the exact Dirichlet comparator returns the original report floor. -/
theorem node_floor (q J L S H i j u R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hR : Γ ⊢[PRAAx] le one R) (hn : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*denominator q J H R) (unit (prescribedStage q J L))) :
    let M := mesh q J (succ (reportSplitStage q J L)) (CountedDiskPrincipalSourceClearance.clearanceDenominator q J L)
    let B := unit (CountedDiskPrincipalReportMargin.separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] distanceBounded z (centeredVertex J S H S j) one (width q J H R)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z meshNear near
  let D := unit (meshExponent q J L+two)
  let E := denominator q J H R
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have bound := stored_lower q J L S H j R z hq hL hS hR
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm H S)) hj) hH hn pay (GaussianRationalHorner.qadd_canonical _ _) near
  have fit := original_payment q J L H R hq pay
  exact raw_floor_from_source q J L _ _
    (lower_weaken _ (num 3) D (num 3) E (unit_positive _) hE (mul_le_mul_left (num 3) fit) bound)
    (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu meshNear)

/-- Twice the inverse radius of the fixed original pole neighborhood. -/
def rate (q J : PTm n) := (num 16*q)*succ (valueCap q J)

/-- The remaining grid test is needed outside the paid off-axis neighborhood.
Each comparison uses the actual squared Gaussian distance or cleared natural
coordinates, including the original counted-stage precision. -/
def outsideBand (q J L S H j u : PTm n) : Fm PTm n :=
  let R := rate q J
  let E := denominator q J H R
  let z := chartPoint (vertexCenter J S H j) u
  let center := centeredVertex J S H S j
  let size := GaussianRationalMetric.qnormSq (GaussianRationalMetric.qsub z center)
  let cut := GaussianRationalMetric.squaredTolerance one (width q J H R)
  lt (R*height j (S*H)) S ⋎
    (lt (unit (prescribedStage q J L)) (PrincipalPrescribedCofinalComparison.cost q J*E) ⋎
      lt (RationalArgmin.left cut size) (RationalArgmin.left size cut))

theorem floor_or_outside (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (CountedDiskPrincipalSourceClearance.clearanceDenominator q J L)
    let B := unit (CountedDiskPrincipalReportMargin.separationPrecision L)
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideBand q J L S H j u) := by
  intro M B meshNear
  let R := rate q J
  let z := chartPoint (vertexCenter J S H j) u
  let E := denominator q J H R
  let center := centeredVertex J S H S j
  let size := GaussianRationalMetric.qnormSq (GaussianRationalMetric.qsub z center)
  let cut := GaussianRationalMetric.squaredTolerance one (width q J H R)
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 15)) hq) (Common.one_le_succ _)
  refine (lt_or_le (R*height j (S*H)) S).orE (.orI₂ (.orI₁ Prf.hyp0)) ?_
  refine (lt_or_le (unit (prescribedStage q J L)) (PrincipalPrescribedCofinalComparison.cost q J*E)).orE
    (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le (RationalArgmin.left cut size) (RationalArgmin.left size cut)).orE
    (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))) ?_
  exact .orI₁ (node_floor q J L S H i j u R hq.wk.wk.wk hL.wk.wk.wk hS.wk.wk.wk hH.wk.wk.wk
    hl.wk.wk.wk hr.wk.wk.wk hj.wk.wk.wk hu.wk.wk.wk hR.wk.wk.wk hyp2 Prf.hyp1 meshNear.wk.wk.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalOrdinateBand
