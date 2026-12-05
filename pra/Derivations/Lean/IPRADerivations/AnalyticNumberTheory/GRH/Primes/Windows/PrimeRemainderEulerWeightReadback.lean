import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedWeightedMangoldtAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservedEntryFold
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerWeightedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead

/-! The original harmonic Mangoldt weight in the prime-window coefficient
is the sampled Euler logarithm at the same harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerWeightReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt wt_at S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open GaussianRationalHorner (qmul qzero canonical_unique ofGaussian_canonical ofGaussian_represents)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open RationalGaussianEmbedding (embed embed_congr embed_canonical native embed_from_representation embed_multiply)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open GammaEulerMesh (factorial_positive factorial_quotient)
open StandardGaussianFiniteFolds (naturalPoint)
open RetainedPrimePowerCoefficients (indicator base exponent indicator_support)
open RetainedEulerWeightedProduct (logWeight)
open PrimeRemainderHarmonicBound (logNum twistedResidue)
open ComplexPhase (logSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

private theorem natural_fraction (a : PTm n) :
    Γ ⊢[PRAAx] naturalPoint a ≐ embed (fraction a one) :=
  canonical_unique _ _ (native (ZT.ofNat a)) one (ofGaussian_canonical _ _ (le_refl one))
    (embed_canonical _) (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (embed_from_representation _ _ _ (fraction_represents _ _ (le_refl one)))

private theorem scaled_fraction (a b D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (naturalPoint a) (embed (fraction b D)) ≐ embed (fraction (a*b) D) :=
  (qmul_congr (natural_fraction a) (.eqRefl _)).eqTrans
    ((embed_multiply _ _).eqSymm.eqTrans
      ((embed_congr (fraction_multiply a one b D (le_refl one) hD)).eqTrans
        (embed_congr (fraction_congr (.eqRefl _) (one_mul _)))))

theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [NonprincipalExponentCoefficient.subst_naturalPoint]

theorem natural_zero : Γ ⊢[PRAAx] naturalPoint (zero : PTm n) ≐ qzero :=
  canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl one))
    (GaussianRationalSyntheticDivision.qzero_canonical) (le_refl _) (ofGaussian_represents _ _ (le_refl _))
    (GaussianRationalHorner.zero_represents _)

/-- Reading at any later exact factorial changes neither the harmonic
numerator's value nor its canonical Gaussian logarithm code. -/
theorem harmonic_log_at_factorial (l t L : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*t) L) :
    Γ ⊢[PRAAx] embed (fraction (logNum (GammaEulerConstantName.mesh l) (fact L) t) (fact L)) ≐ logSample l t := by
  let M := GammaEulerConstantName.mesh l
  let P := M*t
  let F := fact L
  let G := fact P
  let d := logNum M F t
  have hM : Γ ⊢[PRAAx] le M P := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left M ht)
  have sum := natEq (eq_add_of_le (S_mono F hM))
  have upper := natEq (S_denom (le_refl P) hL)
  have lower := natEq (S_denom hM hL)
  change Γ ⊢[PRAAx] embed (fraction d F) ≐ embed (GammaMeshRobinLogBridge.harmonicLog t M)
  apply embed_congr
  apply RationalFiniteSum.canonical_equal _ _ (ZT.ofNat d) (GammaMeshRobinLogBridge.harmonicNumerator t M) F G
    (RationalNormalForm.normalize_well_formed _ _ (factorial_positive L))
    (RationalNormalForm.normalize_well_formed _ _ (factorial_positive P))
    (fraction_represents _ _ (factorial_positive L))
    (RationalIntegerNormalization.normalize_preserves_value _ _ (factorial_positive P))
    (factorial_positive L) (factorial_positive P)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [GammaMeshRobinLogBridge.harmonicNumerator,ZT.toZ]
  dsimp only [P,G,F,d,logNum] at sum upper lower ⊢
  ipra_simps
  linear_combination upper - lower - 𝔞 (fact (M*t))*sum

private theorem indicator_cases (t : PTm n) : Γ ⊢[PRAAx] (indicator t ≐ zero) ⋎ (indicator t ≐ one) := by
  unfold indicator
  exact Foundations.BoundedSyntax.bit_cases _ _

theorem indicator_zero : Γ ⊢[PRAAx] indicator (zero : PTm n) ≐ zero := by
  refine (indicator_cases zero).orE Prf.hyp0 ?_
  let Δ := (indicator (zero : PTm n) ≐ one)::Γ
  have support := indicator_support zero (Prf.hyp0 : Δ ⊢[PRAAx] indicator zero ≐ one)
  have basePos := le_trans Common.one_le_two support.andE₁.andE₁
  have bound := le_congr (.eqRefl _) support.andE₂.andE₂ (le_base_pw support.andE₂.andE₁)
  exact lt_zero_absurd _ (le_trans basePos bound)

/-- The actual natural weighted Mangoldt summand, divided by its
factorial, is the literal Euler log weight at the matching mesh. -/
theorem mangoldt_at_factorial (l t L : PTm n)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*t) L) :
    let F := fact L
    Γ ⊢[PRAAx] embed (fraction (Lam wt t (pairT (GammaEulerConstantName.mesh l) F)) F) ≐ logWeight l t := by
  intro F
  let M := GammaEulerConstantName.mesh l
  let d := logNum M F (base t)
  let I := indicator t
  have hF := factorial_positive (Γ := Γ) L
  have read : Γ ⊢[PRAAx] Lam wt t (pairT M F) ≐ I*d :=
    (RetainedWeightedMangoldtAgreement.weighted_mangoldt_at wt t (pairT M F)).eqTrans
      (congrMul (.eqRefl I) (wt_at (base t) M F))
  have start : Γ ⊢[PRAAx] embed (fraction (Lam wt t (pairT M F)) F) ≐
      qmul (naturalPoint I) (embed (fraction d F)) :=
    (embed_congr (fraction_congr read (.eqRefl _))).eqTrans (scaled_fraction I d F hF).eqSymm
  refine start.eqTrans ?_
  refine (indicator_cases t).orE ?_ ?_
  · have I0 : (I ≐ zero)::Γ ⊢[PRAAx] naturalPoint I ≐ qzero := (natural_congr Prf.hyp0).eqTrans natural_zero
    exact ((qmul_congr I0 (.eqRefl _)).eqTrans (qmul_zero_left _)).eqTrans
      ((qmul_congr I0 (.eqRefl (logSample l (base t)))).eqTrans (qmul_zero_left _)).eqSymm
  · let Δ := (I ≐ one)::Γ
    have support := indicator_support t (Prf.hyp0 : Δ ⊢[PRAAx] I ≐ one)
    have ht : Δ ⊢[PRAAx] le one (base t) := le_trans Common.one_le_two support.andE₁.andE₁
    have b : Δ ⊢[PRAAx] le (base t) t :=
      le_congr (.eqRefl _) support.andE₂.andE₂ (le_base_pw support.andE₂.andE₁)
    exact qmul_congr (.eqRefl _) (harmonic_log_at_factorial l (base t) L ht
      (le_trans (mul_le_mul_left M b) hL.wk))

open GaussianRationalHorner (canonical qmul_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalReciprocal (power subst_power)
open ComplexQuarticVariation (weight subst_weight)
open PrimeRemainderEntryCoefficient (normalizedSample)

private theorem natural_mul (a b : PTm n) : Γ ⊢[PRAAx]
    qmul (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a*b) :=
  (qmul_congr (.eqRefl (naturalPoint a)) (natural_fraction b)).eqTrans
    ((scaled_fraction a b one (le_refl _)).eqTrans (natural_fraction (a*b)).eqSymm)

private theorem clear_weight (l t L : PTm n) (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*t) L) :
    let F := fact L
    let A := Lam wt t (pairT (GammaEulerConstantName.mesh l) F)
    Γ ⊢[PRAAx] qmul (naturalPoint F) (logWeight l t) ≐ naturalPoint A := by
  intro F A
  have hF := factorial_positive (Γ := Γ) L
  have cancel : Γ ⊢[PRAAx] embed (fraction (F*A) F) ≐ embed (fraction A one) :=
    (GaussianStirlingOddCoefficients.fraction_embed _ _ hF).eqTrans
      ((GaussianStirlingOddCoefficients.fraction_equal (F*A) F A one hF (le_refl _) (by ipra_ring)).eqTrans
        (GaussianStirlingOddCoefficients.fraction_embed _ _ (le_refl _)).eqSymm)
  exact (qmul_congr (.eqRefl _) (mangoldt_at_factorial l t L hL).eqSymm).eqTrans
    ((scaled_fraction F A F hF).eqTrans (cancel.eqTrans (natural_fraction A).eqSymm))

/-- The finite strict-right Euler weight without a character. The
logarithm of the prime base and the logarithm of the integer use the
same observation mesh. -/
def realEulerRow (E K l k t : PTm n) : PTm n :=
  qmul (logWeight l t) (qmul (weight K (succ E) E t) (power (logSample l t) k))

ipra_subst realEulerRow [RetainedEulerWeightedProduct.subst_logWeight,subst_weight,subst_power,
  ComplexPhase.subst_logSample,PTm.subst_succ]

/-- Cancel the integer in the sampled positive-power weight against
the exact original N! reciprocal. The resulting row uses the actual
Euler logarithm, original root-weight sample, and original residue
selector at the strict-right point (E+1)/E. -/
theorem cleared_sampled_row (d q N L E K l k t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (htN : Γ ⊢[PRAAx] le t N)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*t) L) :
    let C := twistedResidue d q t*Lam wt t (pairT (GammaEulerConstantName.mesh l) (fact L))*quo (fact N) t
    let P := power (logSample l t) k
    Γ ⊢[PRAAx] qmul (naturalPoint C) (qmul (normalizedSample K E t) P) ≐
      qmul (naturalPoint (fact N*fact L)) (qmul (naturalPoint (twistedResidue d q t)) (realEulerRow E K l k t)) := by
  intro C P
  let H := fact N
  let F := fact L
  let A := Lam wt t (pairT (GammaEulerConstantName.mesh l) F)
  let B := twistedResidue d q t
  let W := weight K (succ E) E t
  let V := qmul W P
  let S := logWeight l t
  let NP := fun a : PTm n => naturalPoint a
  have swap : Γ ⊢[PRAAx] C*t ≐ (H*B)*A :=
    (by dsimp only [C,H,F,A,B]; ipra_ring : Γ ⊢[PRAAx] C*t ≐ (quo (fact N) t*t)*(B*A)).eqTrans
      ((congrMul ((mul_comm _ _).eqTrans (factorial_quotient t N ht htN)) (.eqRefl _)).eqTrans (by ipra_ring))
  have toScalar : Γ ⊢[PRAAx] qmul (NP C) (qmul (normalizedSample K E t) P) ≐ qmul (NP ((H*B)*A)) V :=
    (qmul_congr (.eqRefl _) (qmul_associative (NP t) W P)).eqTrans
      ((qmul_associative (NP C) (NP t) V).eqSymm.eqTrans
        (qmul_congr ((natural_mul C t).eqTrans (natural_congr swap)) (.eqRefl _)))
  have scale : Γ ⊢[PRAAx] qmul (NP (H*F)) (qmul (NP B) (qmul S V)) ≐
      qmul (NP ((H*B)*A)) V := by
    have factors : Γ ⊢[PRAAx] qmul (NP (H*F)) (NP B) ≐ qmul (NP (H*B)) (NP F) :=
      (natural_mul _ _).eqTrans ((natural_congr (by ipra_ring)).eqTrans (natural_mul _ _).eqSymm)
    exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr factors (.eqRefl _)).eqTrans
      ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (qmul_associative _ _ _).eqSymm).eqTrans
        ((qmul_congr (.eqRefl _) (qmul_congr (clear_weight l t L hL) (.eqRefl _))).eqTrans
          ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (natural_mul _ _) (.eqRefl _)))))))
  exact toScalar.eqTrans scale.eqSymm

theorem log_weight_zero (l : PTm n) : Γ ⊢[PRAAx] logWeight l zero ≐ qzero :=
  (qmul_congr
    ((natural_congr indicator_zero).eqTrans natural_zero)
    (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem real_euler_row_zero (E K l k : PTm n) : Γ ⊢[PRAAx] realEulerRow E K l k zero ≐ qzero :=
  (qmul_congr (log_weight_zero l) (.eqRefl _)).eqTrans (qmul_zero_left _)

open GaussianRationalPowerAlgebra (qmul_shuffle)
open ChangedLevelCharacterSamples (sample)
open RetainedVaryingEulerCutoff (data eulerBody euler_body_at)
open RetainedVaryingEulerLogCutoff (orderData eulerOrderBody weighted_body_at)

/-- Multiplying the normalized prime-window row by the original
character sample gives exactly the strict-right Euler row at zero
ordinate, including every finite logarithmic order. -/
theorem with_character_at_real (q o c E K p l k t : PTm n) :
    Γ ⊢[PRAAx] qmul (sample q o c t) (realEulerRow E K l k t) ≐
      inst2 eulerOrderBody t (orderData l k zero (data q o c l K p (succ E) E zero zero one)) := by
  let C := sample q o c t
  let A := logWeight l t
  let W := weight K (succ E) E t
  let P := power (logSample l t) k
  have weighted : Γ ⊢[PRAAx] ComplexQuarticVariation.weightedPhase K p (succ E) E zero zero one t ≐ W :=
    (qmul_congr (.eqRefl _) (PrincipalRealAxisHead.phase_one p t zero zero one (le_refl _) (.eqRefl _))).eqTrans
      (GaussianReciprocalHorner.qmul_one_right W (ofGaussian_canonical _ _ (GaussianCoefficientNameBounds.unit_positive K)))
  have coeff : Γ ⊢[PRAAx] RetainedVaryingEulerCoefficient.eulerTerm q o c l K p (succ E) E zero zero one t ≐
      qmul A (qmul C W) := qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) weighted)
  have row := (weighted_body_at true eulerBody l k zero (data q o c l K p (succ E) E zero zero one) t).eqTrans
    (qmul_congr (.eqRefl P) ((euler_body_at q o c l K p (succ E) E zero zero one t).eqTrans coeff))
  have product : Γ ⊢[PRAAx] qmul C (qmul A (qmul W P)) ≐ qmul P (qmul A (qmul C W)) :=
    (qmul_associative C A (qmul W P)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative W P)).eqTrans
        ((qmul_shuffle C A P W).eqTrans
          ((qmul_congr (qmul_commutative C P) (qmul_commutative A W)).eqTrans
            ((qmul_associative P C (qmul W A)).eqTrans
              (qmul_congr (.eqRefl P) ((qmul_associative C W A).eqSymm.eqTrans (qmul_commutative _ _)))))))
  exact product.eqTrans row.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerWeightReadback
