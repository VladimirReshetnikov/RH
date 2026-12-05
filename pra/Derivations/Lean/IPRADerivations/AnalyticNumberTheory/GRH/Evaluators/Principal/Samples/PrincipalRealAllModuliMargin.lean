import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAllModuliFloor

/-! The original real principal comparator has magnitude at least
1/(4q³) throughout [1/2,1), for every positive modulus q. Both the
cutoff and the root precision are the literal counted-report choices. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAllModuliMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower)
open PrincipalTaylorPoleCorrection (mean boundaryValue)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open ComplexQuarticVariation (weightedPhase)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Signed lower bound at any finite modulus-aligned cutoff satisfying
the root-weight and integer-rounding inequalities. -/
theorem raw_lower (J q L K p a b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le one L) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den) (real : Γ ⊢[PRAAx] tp ≐ tn)
    (clock : Γ ⊢[PRAAx] le (num 512*pw q (num 3)*((q*L)*(q*L))) (unit K))
    (weight : Γ ⊢[PRAAx] le (num 128*pw q (num 4)*rootWeight K a b L) (unit K)) :
    let H := q*L
    Γ ⊢[PRAAx] lower (rawCorrected H q K p a b tp tn den (anchor J) (centeredQuery J a b tp tn den))
      one (num 4*q*q*q) := by
  intro H
  let D := unit K
  let V := rootWeight K a b H
  let s := weightedPhase K p a b tp tn den H
  let r := phi q*L*V
  have hb := le_trans ha hab
  have hp := unit_positive (Γ := Γ) K
  have wei := PrincipalRealAxisHead.real_weight K p a b tp tn den H hd real
  have inner := (qmul_congr (.eqRefl (radiusPoint H one)) wei).eqTrans
    ((radius_multiply H one V D (le_refl one) hp).eqTrans (radius_congr (.eqRefl _) (one_mul _)))
  have reduce : Γ ⊢[PRAAx] boundaryValue q H s ≐ radiusPoint r D :=
    (qmul_congr (.eqRefl (mean q)) inner).eqTrans ((radius_multiply (phi q) q (H*V) D hq hp).eqTrans
      ((radius_congr (by dsimp only [r,H]; ipra_ring) (mul_comm q D)).eqTrans (radius_rescale r D q hp hq)))
  have edge := reduce.eqTrans ((radius_rescale r D b hp hb).eqSymm.eqTrans
    (radius_congr (by dsimp only [r]; ipra_ring : Γ ⊢[PRAAx] r*b ≐ b*phi q*L*V) (mul_comm D b)))
  have signed := PrincipalRealAllModuliFloor.numerator q K a b L hq ha hab half hL clock weight
  have hR := positive_product _ _ (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 3)) hq) hq) hq
  apply PrincipalRealLeftMargin.of_numerator J H q K p a b tp tn den _ _ hq hb hd hR real hab _ edge
  ipra_le sl signed using
    try dsimp only [H,V,PrincipalRealSieveTransfer.boundary,PrincipalRealSieveTransfer.weightedMass] at *
    try ipra_simps
    ring

/-- Every literal original principal report comparator on the real
axis and in [1/2,1) clears the 1/(4q³) floor with its prescribed clocks. -/
theorem scheduled_lower (q J L a b tp tn : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] le one a) (left : Γ ⊢[PRAAx] lt a b) (half : Γ ⊢[PRAAx] le b (two*a))
    (real : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] lower (CountedDiskPrincipalMeshComparator.rawSample q J L a b tp tn b) one (num 4*q*q*q) := by
  let k := PrincipalTaylorPrescribedBudget.prescribedStage q J L
  let s := PrincipalTaylorPrescribedAgreement.workingPrecision q J (CountedDiskPrincipalMeshComparator.precision q J L)
  let t := PrincipalTaylorPrescribedBudget.activeShell q J s k
  let N := RawCharacterPrunedSampling.shortCutoff q t
  let B := GaussianRootSchedule.binaryLength q+two*t
  let P := RawCharacterPrunedSampling.inputPrecision s N
  let K := PrincipalTaylorOuterRows.samplingClock q J k B P b
  have h := PrincipalRealSievePrecision.prescribed q J L a b hq ha left half
  exact raw_lower J q _ K P a b _ _ b hq (unit_positive _) ha (le_of_lt left) half
    (le_trans ha (le_of_lt left)) real h.andE₁ h.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAllModuliMargin
