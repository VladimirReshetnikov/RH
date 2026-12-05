import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRawReport

/-! At every signed mesh node with physical real part at least two,
the raw principal floor follows from the right-strip Dirichlet estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRawRight

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add code scale normSq eval_re_code eval_im_code)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator precision)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qadd represents qadd_represents represents_congr ofGaussian_represents positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (qsub_represents squaredTolerance comparison_of_cleared squared_tolerance_represents)
open GaussianRootAlgebra (equal_of_values equal_refl re_add im_add re_sub im_sub re_scale im_scale)
open GaussianRootSchedule (binaryLength)
open PrincipalMeanFreeTable (natural_radius)
open PrincipalRawRightStripMargin (corrected_lower_sharp)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorPrescribedBudget (activeShell prescribedStage suffixPrecision majorantBits majorant_caps)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The centered query preserves the real part of the physical pole
multiplier for any signed ordinate with the shared raw denominator. -/
theorem pole_lower (J a d tpos tneg : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (ha : Γ ⊢[PRAAx] le (two*d) a) :
    Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus (anchor J) one) one)
      (centeredQuery J a d tpos tneg d)) one one := by
  let A := anchor J
  let z := centeredQuery J a d tpos tneg d
  let R := scale d (radiusNumerator (monus A one))
  let D := add (radiusNumerator a) (ComplexPhase.numerator tpos tneg)
  let U := scale d (radiusNumerator A)
  let V := GaussianRootAlgebra.sub D U
  let W := code ⟨a,d⟩ ⟨tpos,tneg⟩
  let Y := code (ZT.ofNat zero) (⟨tpos,tneg⟩ : ZT n)
  have repD := qadd_represents (weightCoordinate a d) (ordinate tpos tneg d) _ _ d hd
    (radius_represents a d hd) (ofGaussian_represents (ComplexPhase.numerator tpos tneg) d hd)
  have repU : Γ ⊢[PRAAx] represents (GaussianRationalNaturalScale.naturalPoint A) U d :=
    represents_congr (natural_radius A).eqSymm (equal_refl _) (one_mul _)
      (GaussianRationalHorner.represents_rescale _ _ _ _ (radius_represents A one (le_refl one)))
  have repV : Γ ⊢[PRAAx] represents z V d :=
    qsub_represents (coordinate a d tpos tneg d) _ D U d hd repD repU
  have repR : Γ ⊢[PRAAx] represents (radiusPoint (monus A one) one) R d :=
    GaussianRationalSyntheticDivision.rescale_to _ _ one d d
      (radius_represents (monus A one) one (le_refl _)) (one_mul d)
  have ea := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  have parts : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add R V) W := by
    apply equal_of_values
    · dsimp only [R,V,D,U,W]
      rw [re_add,re_sub,re_add,re_scale,re_scale]
      dsimp only [radiusNumerator,ComplexPhase.numerator]
      repeat rw [eval_re_code]
      simp only [ZT.toZ,ZT.ofNat,A]
      ipra_simps
      linear_combination -𝔞(d)*ea
    · dsimp only [R,V,D,U,W]
      rw [im_add,im_sub,im_add,im_scale,im_scale]
      dsimp only [radiusNumerator,ComplexPhase.numerator]
      repeat rw [eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  have repW := represents_congr (.eqRefl _) parts (.eqRefl _) (qadd_represents _ _ R V d hd repR repV)
  have norm : 𝔞 (normSq W) = (𝔞 a-𝔞 d)^2+𝔞 (normSq Y) := by
    rw [ComplexLogarithmRemainder.normSq_eval (Γ := Γ) W,ComplexLogarithmRemainder.normSq_eval (Γ := Γ) Y]
    dsimp only [W,Y]
    rw [eval_re_code,eval_im_code,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  have cap : Γ ⊢[PRAAx] le (d*d) (normSq W) := by
    ipra_le 𝔞 a*sl ha + sl (zero_le (normSq Y)) with norm
  exact lower_from_representation _ _ _ _ _ hd (le_refl _) repW
    (le_congr (by ipra_ring) (by ipra_ring) cap)

theorem sample_floor (q J L a d tpos tneg : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] le one d) (ha : Γ ⊢[PRAAx] le (two*d) a) :
    Γ ⊢[PRAAx] lower (rawSample q J L a d tpos tneg d) one (floorDenominator q J L) := by
  let E := meshExponent q J L
  let F := floorDenominator q J L
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let t := activeShell q J s k
  let r := suffixPrecision q J s k
  let N := shortCutoff q t
  let p := inputPrecision s N
  let K := samplingClock q J k (binaryLength q+two*t) p d
  have small : Γ ⊢[PRAAx] le one (num 13+num 11*(binaryLength (num 128*L)+num 5)) :=
    le_trans (Common.one_le_succ (num 12)) (le_add_right _ _)
  have he : Γ ⊢[PRAAx] le (num 18) E := le_trans (majorant_caps q J hq).andE₁
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (majorantBits q J) small))
  have hs : Γ ⊢[PRAAx] le (num 7) s := le_trans (le_of_eq_add (d := num 11) (by ipra_ring))
    (le_trans he (le_trans (le_succ_self E) (le_trans (le_add_right _ two) (le_add_right _ _))))
  have hp : Γ ⊢[PRAAx] le (num 7) p := le_trans hs (le_add_right _ _)
  have h5 : Γ ⊢[PRAAx] le (num 5) (two*t) := by
    have geom : Γ ⊢[PRAAx] le r (two*t) := by
      change Γ ⊢[PRAAx] le r (two*(num 5*r))
      ipra_le 9*sl (zero_le r)
    exact le_trans (le_of_eq_add (d := two) (by ipra_ring)) (le_trans hs (le_trans (le_add_right _ _) geom))
  have length : Γ ⊢[PRAAx] le (num 17) N :=
    le_trans (le_of_eq_add (d := num 15) (by ipra_ring))
      (le_trans (le_congr (pw_numeral 2 5) (.eqRefl _) (unit_monotone h5))
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq)))
  have large := corrected_lower_sharp N q K p a d tpos tneg d (anchor J) _ hq length hp hd ha hd
    (pole_lower J a d tpos tneg hd ha)
  have six : Γ ⊢[PRAAx] le (num 6) (succ E) :=
    le_trans (le_of_eq_add (d := num 12) (by ipra_ring)) (le_trans he (le_succ_self _))
  have hF : Γ ⊢[PRAAx] le (num 64) F :=
    le_congr (pw_numeral 2 6) (.eqRefl _) (unit_monotone six)
  have fit : Γ ⊢[PRAAx] le (one*num 64) (num 11*F) :=
    le_trans (le_congr (one_mul _).eqSymm (.eqRefl _) hF)
      (le_congr (one_mul F) (.eqRefl _) (mul_le_mul_right F (Common.one_le_succ (num 10))))
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have amount : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance one F) (squaredTolerance (num 11) (num 64)) :=
    comparison_of_cleared _ _ _ _ (F*F) (num 64*num 64) (positive_product F F (unit_positive _) (unit_positive _))
      (positive_product _ _ h64 h64) (squared_tolerance_represents one F (unit_positive _))
      (squared_tolerance_represents (num 11) (num 64) h64)
      (le_congr (by ipra_ring) (by ipra_ring) (PhiLower.le_mul_mono fit fit))
  exact RationalArgmin.transitive amount large

/-- The eligible-list, disk and proximity guards are unnecessary on
the portion of a chart lying in the closed physical right strip. -/
theorem node_floor_on_right (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : let z := chartPoint (vertexCenter J S H j) u
      Γ ⊢[PRAAx] le (two*rawDen z) (realNumerator (anchor J) z)) :
    Γ ⊢[PRAAx] nodeFloor q J L S H j u := by
  let z := chartPoint (vertexCenter J S H j) u
  exact sample_floor q J L _ _ (imaginaryPositive z) (imaginaryNegative z) hq (raw_den_positive z) ha

/-- To verify a signed node it suffices to handle the strict left
part of the physical chart. Equality at real part two is already paid. -/
theorem node_floor_of_left_test (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (left : let z := chartPoint (vertexCenter J S H j) u
      Γ ⊢[PRAAx] lt (realNumerator (anchor J) z) (two*rawDen z) ⟶ nodeFloor q J L S H j u) :
    Γ ⊢[PRAAx] nodeFloor q J L S H j u := by
  let z := chartPoint (vertexCenter J S H j) u
  exact (lt_or_le (realNumerator (anchor J) z) (two*rawDen z)).orE
    (left.wk.impE Prf.hyp0) (node_floor_on_right q J L S H j u hq.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRawRight
