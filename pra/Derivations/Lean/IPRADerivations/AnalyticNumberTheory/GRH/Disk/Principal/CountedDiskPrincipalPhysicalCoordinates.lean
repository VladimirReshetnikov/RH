import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalPoleOrdinateFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase

/-! Recenter a principal contour sample at abscissa one and its own signed
ordinate. Its distance from the resulting mesh vertex depends only on
the real coordinate of the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPhysicalCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_sq)
open ComplexLogarithmRemainder (re im code normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (re_sub im_sub)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qsub_represents bounded_of_same_denominator)
open GaussianRationalDistanceOrder (distance_radius_mono)
open CountedDiskPrincipalBoundaryCoordinates (imaginaryPositive imaginaryNegative realNumerator real_from_radius)
open PrincipalPoleOrdinateFloor (height)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (b H tp tn : PTm n) := monus (b*H+tp) tn

/-- The signed ordinate inside the rectangle is an actual nonnegative
mesh row at the original denominator of the Gaussian sample. -/
theorem row_coordinates (b H tp tn : PTm n)
    (h : Γ ⊢[PRAAx] le (height tp tn) (b*H)) :
    let j := row b H tp tn
    Γ ⊢[PRAAx] le j (two*(b*H)) ⋏ (b*H+tp ≐ tn+j) ⋏ (height j (b*H) ≐ height tp tn) := by
  intro j
  have p := le_trans (Common.le_add_monus tp tn) (add_le_add_left tn (le_trans (le_add_right _ _) h))
  have m := le_trans (Common.le_add_monus tn tp) (add_le_add_left tp (le_trans (le_add_left _ _) h))
  have ej : Γ ⊢[PRAAx] b*H+tp ≐ tn+j := eq_add_of_le (le_congr (.eqRefl _) (add_comm tp (b*H)) m)
  have e := natEq ej
  have upper : Γ ⊢[PRAAx] le j (two*(b*H)) := by
    ipra_le sl p using linear_combination e
  have eheight : Γ ⊢[PRAAx] height j (b*H) ≐ height tp tn := by
    apply zabs_congr
    dsimp only [ZT.toZ]
    ipra_simps
    linear_combination -e
  exact .andI upper (.andI ej eheight)

/-- The distance from a physical sample to its abscissa-one vertex on
the same horizontal line is bounded by the absolute real displacement. -/
theorem horizontal_distance (J H z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (monus (num 16*anchor J) one) (num 16)) :
    let b := rawDen z
    let a := realNumerator (anchor J) z
    let tp := imaginaryPositive z
    let tn := imaginaryNegative z
    let j := row b H tp tn
    (Γ ⊢[PRAAx] le (height tp tn) (b*H)) →
    (Γ ⊢[PRAAx] distanceBounded z (centeredVertex J b H b j) (height a b) b) := by
  intro b a tp tn j box
  let G := rawGaussian z
  let V := vertexNumerator J b H b j
  let W := GaussianRootAlgebra.sub G V
  have read := real_from_radius (anchor J) (num 16) z (anchor_positive J) (Common.one_le_succ _) hz
  have hb := read.andE₁
  have realEq := natEq read.andE₂.andE₂
  have imagEq := natEq (row_coordinates b H tp tn box).andE₂.andE₁
  have exReal : ZT.toZ Γ (re W) = ZT.toZ Γ (⟨a,b⟩ : ZT n) := by
    rw [re_sub]
    dsimp only [V,vertexNumerator]
    rw [eval_re_code]
    dsimp only [ZT.toZ]
    dsimp only [a,b,G]
    ipra_simps
    linear_combination realEq
  have exImag : ZT.toZ Γ (im W) = 0 := by
    rw [im_sub]
    dsimp only [V,vertexNumerator]
    rw [eval_im_code]
    dsimp only [ZT.toZ]
    dsimp only [j,tp,tn,imaginaryPositive,imaginaryNegative,G] at imagEq ⊢
    ipra_simps
    linear_combination imagEq
  have ex : Γ ⊢[PRAAx] normSq W ≐ height a b*height a b := by
    apply deriveNat
    dsimp only [height]
    rw [normSq_eval (Γ := Γ) W,zabs_sq (⟨a,b⟩ : ZT n),exReal,exImag]
    ring
  exact bounded_of_same_denominator hb
    (qsub_represents _ _ G V b hb (raw_represents z) (centered_vertex_represents J b H b j hb))
    (le_congr ex.eqSymm (.eqRefl _) (le_refl _))

/-- The entire signed circle, including its top and bottom points,
has imaginary numerator at most its denominator times H+4. -/
theorem chart_height (J S H j u : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    let z := CountedDiskRetainedTaylorChart.chartPoint (CountedDiskPrincipalTaylorChart.vertexCenter J S H j) u
    Γ ⊢[PRAAx] le (height (imaginaryPositive z) (imaginaryNegative z)) (rawDen z*(H+num 4)) := by
  intro z
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  let b := rawDen z
  let V := ComplexPhase.numerator tp tn
  let y := RawCharacterWeightedPhaseAgreement.ordinate tp tn b
  let R := H+num 4
  have hb := raw_den_positive (Γ := Γ) z
  have phase := CountedDiskPrincipalBoundaryPhase.chart_phase_bound J S H j u hS hH hj hu
  have cancel := GaussianDeterminantSignTransport.negative_involution y (GaussianRationalHorner.ofGaussian_canonical V b hb)
  have pos := GaussianRationalReciprocal.bound_congr cancel (.eqRefl R) (.eqRefl one)
    (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have sq := (GaussianRationalMetric.bounded_iff y V b R one hb (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents V b hb)).iffMp pos
  have norm : Γ ⊢[PRAAx] normSq V ≐ height tp tn*height tp tn := by
    apply deriveNat
    dsimp only [height]
    rw [normSq_eval (Γ := Γ) V,zabs_sq (⟨tp,tn⟩ : ZT n)]
    dsimp only [V,ComplexPhase.numerator]
    rw [eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  apply Common.le_of_sq_le
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (one*one)*normSq V ≐ normSq V).eqTrans norm) (by dsimp only [R,b]; ipra_ring) sq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPhysicalCoordinates
