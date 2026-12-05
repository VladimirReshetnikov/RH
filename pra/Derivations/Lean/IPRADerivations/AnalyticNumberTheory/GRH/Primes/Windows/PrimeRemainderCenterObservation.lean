import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedLogDerivative
import IPRADerivations.Analysis.Logarithm.Local.DyadicComplexLogarithm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-! Assemble the center observation from the original cofinal principal
and retained charts, with the supplied retained ordinals of the
twisted characters. Round its real coordinate on the actual harmonic
denominator used by the signed prime-window data. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open CenteredGeometricPrimeMoment (Data withHarmonicSlope)
open ComplexLogarithmRemainder (re)
open DyadicComplexLogarithm (coordinate_error remainder_bound remainderCoordinate roundedCoordinate)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GeneratedExponentTables (count)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedObservation (s q o J : PTm n) : PTm n :=
  PrimeRemainderRetainedLogDerivative.logDerivativeAtOne
    (PrimeRemainderRetainedLogDerivative.quotientClock s q o J) q o J

def principalObservation (s q J : PTm n) : PTm n :=
  PrimeRemainderPrincipalLogDerivative.logDerivativeAtOne q J
    (PrimeRemainderPrincipalLogDerivative.reportStage q J
      (PrimeRemainderPrincipalLogDerivative.quotientClock s q J))

/-- The final ordinal is the regularized principal factor. All
preceding ordinals use their actual retained tables. -/
def baseObservation (s q o J : PTm n) : PTm n :=
  sel (eqb o (count q)) (principalObservation s q J) (retainedObservation s q o J)

theorem base_retained (s q o J : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] baseObservation s q o J ≐ retainedObservation s q o J :=
  sel_zero (eqb_of_ne (Common.ne_of_lt ho))

theorem base_principal (s q o J : PTm n) (ho : Γ ⊢[PRAAx] o ≐ count q) :
    Γ ⊢[PRAAx] baseObservation s q o J ≐ principalObservation s q J :=
  sel_one (eqb_of_eq ho)

def rowBody : PTm 2 :=
  let p := var 1
  let q := fstT (fstT p)
  let d := sndT (fstT p)
  let J := fstT (fstT (sndT p))
  let s := sndT (fstT (sndT p))
  let i := var 0
  let twist := entry (sndT (sndT p)) i
  qsub (retainedObservation s (q*d) twist J) (baseObservation s q i J)

/-- The twist table supplies the nonprincipal level-qd ordinal for
each augmented level-q ordinal. The untwisted side stays at level q. -/
def center (s q d J T : PTm n) : PTm n :=
  let p := pairT (pairT q d) (pairT (pairT J s) T)
  quotient (qsub (sum rowBody (succ (count q)) p) qone) (naturalPoint (phi q))

theorem center_cleared (s q d J T : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let p := pairT (pairT q d) (pairT (pairT J s) T)
    Γ ⊢[PRAAx] qmul (center s q d J T) (naturalPoint (phi q)) ≐
      qsub (sum rowBody (succ (count q)) p) qone := by
  intro p
  let P := phi q
  let V := naturalPoint P
  let u := qsub (sum rowBody (succ (count q)) p) qone
  have hphi : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor : Γ ⊢[PRAAx] lower V one one :=
    lower_from_representation V (radiusNumerator P) one one one (le_refl _) (le_refl _)
      (radius_represents P one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring))
        (Common.mul_le_mul hphi hphi))
  have inv : Γ ⊢[PRAAx] qmul (reciprocal V) V ≐ qone :=
    (qmul_commutative _ _).eqTrans (reciprocal_identity_of_lower V one one (le_refl _) (le_refl _) floor)
  exact (qmul_associative u (reciprocal V) V).eqTrans ((qmul_congr (.eqRefl _) inv).eqTrans
    (qmul_one_right u (qsub_canonical _ _)))

private def roundedCenter (z F : PTm n) : ZT n :=
  roundedCoordinate (re (rawGaussian z)) (rawDen z) F

@[simp] private theorem subst_roundedCenter {m : ℕ} (σ : Fin n → PTm m) (z F : PTm n) :
    (roundedCenter z F).subst σ = roundedCenter (Syn.subst σ z) (Syn.subst σ F) := by
  have h : (re (rawGaussian z)).subst σ = re (rawGaussian (Syn.subst σ z)) := by
    simp only [ComplexLogarithmRemainder.subst_re,GaussianRationalL1.subst_rawGaussian]
  have hp := congrArg ZT.pos h
  have hm := congrArg ZT.neg h
  simp only [roundedCenter,roundedCoordinate,ZT.subst,subst_ap2,PTm.subst_mul,
    GaussianRationalL1.subst_rawDen]
  exact congrArg₂ ZT.mk (congrArg (fun x => quo (Syn.subst σ F*x) (rawDen (Syn.subst σ z))) hp)
    (congrArg (fun x => quo (Syn.subst σ F*x) (rawDen (Syn.subst σ z))) hm)

/-- Both signs of the center and the harmonic slope use the original
factorial denominator from the prime-window arithmetic. -/
def withCenterObservation (data : Data) (z : PTm 1) : Data :=
  let a := roundedCenter z (fact data.arithmetic.horizon)
  withHarmonicSlope { data with centerPos := a.pos, centerNeg := a.neg }

def withChartCenter (data : Data) (s J T : PTm 1) : Data :=
  withCenterObservation data (center s data.arithmetic.modulus data.arithmetic.twist J T)

/-- Cleared real-coordinate error of at most one unit of the actual
harmonic denominator. The two integers here are the terms read by
the original signed centered moment. -/
theorem stored_center_rounding (data : Data) (z : PTm 1) (x : PTm n) :
    let g := withCenterObservation data z
    let a : ZT n := ⟨scalarAt g.centerPos x,scalarAt g.centerNeg x⟩
    let Z := scalarAt z x
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (zabs (ZT.ofNat (rawDen Z)*a-ZT.ofNat F*re (rawGaussian Z))) (rawDen Z) := by
  intro g a Z F
  have pair : a = roundedCenter Z F := by
    dsimp only [a,g,withCenterObservation,withHarmonicSlope,scalarAt]
    change (roundedCenter z (fact data.arithmetic.horizon)).subst (fun _ => x) = _
    simp [subst_roundedCenter,Products.fact,Z,F,scalarAt]
  rw [pair]
  let u := re (rawGaussian Z)
  let D := rawDen Z
  have hD := raw_den_positive (Γ := Γ) Z
  have e : ZT.toZ Γ (ZT.ofNat D*roundedCenter Z F-ZT.ofNat F*u) =
      ZT.toZ Γ (remainderCoordinate u D F) := by
    simpa only [roundedCenter,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat] using coordinate_error (Γ := Γ) u D F hD
  exact le_congr (zabs_congr e).eqSymm (.eqRefl _) (remainder_bound u D F hD)

theorem chart_center_rounding (data : Data) (s J T : PTm 1) (x : PTm n) :
    let g := withChartCenter data s J T
    let Z := scalarAt (center s data.arithmetic.modulus data.arithmetic.twist J T) x
    let a : ZT n := ⟨scalarAt g.centerPos x,scalarAt g.centerNeg x⟩
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (zabs (ZT.ofNat (rawDen Z)*a-ZT.ofNat F*re (rawGaussian Z))) (rawDen Z) :=
  stored_center_rounding data (center s data.arithmetic.modulus data.arithmetic.twist J T) x

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterObservation
