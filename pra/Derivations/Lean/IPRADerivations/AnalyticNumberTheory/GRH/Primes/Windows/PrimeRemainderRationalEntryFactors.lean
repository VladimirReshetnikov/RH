import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFold

/-! Exact factorization of the two terminal-free literal entry terms on
the same proper rational node and the same cutoff position. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryFactors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_power radius_represents)
open GaussianEuclideanDistanceName (fraction_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (commute_nested power_product qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (power powerF qone)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTravelScaling (diagonal_point)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderGeometricHinge
  (arithmeticCoefficient crossing packedGrid packedPrimeHinge primeHinge primeRemainderHinge)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderNegativeEntry (negativeFactor)
open PrimeRemainderRationalColumnSuffix (columnCoefficient columnDenominatorBase columnNumeratorBase)
open PrimeRemainderRationalFold (entryValue)
open PrimeRemainderRationalHinge (originalHinge)
open PrimeRemainderRationalTerminal (columnEntry)
open RationalGaussianEmbedding (embed_canonical embed_from_representation)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_factor_product (j S A t : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint t one) (power (radiusPoint (pw S A) (pw (succ S) A)) j) ≐
      negativeFactor j S A t := by
  let U := pw S A
  let V := pw (succ S) A
  let W := pw V j
  let C := t*pw U j
  have hV : Γ ⊢[PRAAx] le one V := pw_one_le (Common.one_le_succ S) A
  have hW : Γ ⊢[PRAAx] le one W := pw_one_le hV j
  have read : Γ ⊢[PRAAx] negativeFactor j S A t ≐ radiusPoint C W :=
    canonical_unique _ _ _ W (embed_canonical _) (ofGaussian_canonical _ _ hW) hW
      (embed_from_representation _ _ _ (fraction_represents C W hW)) (radius_represents C W hW)
  exact (qmul_congr (.eqRefl _) (radius_power U V j hV)).eqTrans
    ((radius_multiply t one (pw U j) W (le_refl one) hW).eqTrans
      ((radius_congr (.eqRefl _) (one_mul W)).eqTrans read.eqSymm))

/-- Both actual terminal-free literal entries factor through the same
arithmetic coefficient and the same positive node power. -/
theorem literal_entry_factorization (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (y : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt V (sndT y))) :
    let S := scalarAt (packedGrid grid).denominator y
    let A := pw (scalarAt (packedGrid grid).scale y) (num 3)
    let h := originalHinge grid horizon data
    let j := crossing h y
    let t := scalarAt h.primePower y
    let u := scalarAt U (sndT y)
    let v := scalarAt V (sndT y)
    let Z := power (radiusPoint u v) j
    let C := radiusPoint (inst2 (arithmeticCoefficient data) (fstT y) (sndT y)) one
    let F := radiusPoint (monus v u*pw (succ S) A) (monus (v*pw (succ S) A) (u*pw S A))
    Γ ⊢[PRAAx] entryValue grid horizon U V data y ≐
      qmul C (qsub Z (qmul F (qmul Z (negativeFactor j S A t)))) := by
  intro S A h j t u v Z C F
  let w := radiusPoint (pw S A) (pw (succ S) A)
  let W := power w j
  let B := radiusPoint u v
  let s := radiusPoint t one
  let cn := inst2 (arithmeticCoefficient data) (fstT y) (sndT y)
  let J := negativeFactor j S A t
  have high : scalarAt h.largeBase y = pw (succ S) A := by
    simp only [h,S,A,originalHinge,primeRemainderHinge,packedGrid,primeHinge,scalarAt,subst_ap2,
      PTm.subst_num,PTm.subst_succ]
  have low : scalarAt h.smallBase y = pw S A := by
    simp only [h,S,A,originalHinge,primeRemainderHinge,packedGrid,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
  have hA : Γ ⊢[PRAAx] le one (pw (succ S) A) := pw_one_le (Common.one_le_succ S) A
  have posRate : Γ ⊢[PRAAx] radiusPoint (u*pw (succ S) A) (v*pw (succ S) A) ≐ B :=
    radius_rescale u v (pw (succ S) A) hv hA
  have negRate : Γ ⊢[PRAAx] radiusPoint (u*pw S A) (v*pw (succ S) A) ≐ qmul w B :=
    ((radius_multiply (pw S A) (pw (succ S) A) u v hA hv).eqTrans
      (radius_congr (mul_comm _ _) (mul_comm _ _))).eqSymm
  have pos : Γ ⊢[PRAAx] columnEntry true grid horizon U V data y ≐ qmul C Z := by
    change Γ ⊢[PRAAx] qmul C (power (radiusPoint (u*scalarAt h.largeBase y) (v*scalarAt h.largeBase y)) j) ≐ _
    rw [high]
    exact qmul_congr (.eqRefl C) (congrAp2 powerF (.eqRefl j) posRate)
  have neg : Γ ⊢[PRAAx] columnEntry false grid horizon U V data y ≐ qmul C (qmul Z J) := by
    change Γ ⊢[PRAAx] qmul (radiusPoint (cn*t) one)
      (power (radiusPoint (u*scalarAt h.smallBase y) (v*scalarAt h.largeBase y)) j) ≐ _
    rw [high,low]
    have factor : Γ ⊢[PRAAx] radiusPoint (cn*t) one ≐ qmul C s :=
      ((radius_multiply cn one t one (le_refl one) (le_refl one)).eqTrans
        (radius_congr (.eqRefl _) (one_mul one))).eqSymm
    have readPower := (congrAp2 powerF (.eqRefl j) negRate).eqTrans
      ((power_product w B j).eqTrans (qmul_commutative W Z))
    exact (qmul_congr factor readPower).eqTrans ((qmul_shuffle C s Z W).eqTrans
      ((qmul_associative C Z (qmul s W)).eqTrans
        (qmul_congr (.eqRefl C) (qmul_congr (.eqRefl Z) (negative_factor_product j S A t)))))
  unfold entryValue
  change Γ ⊢[PRAAx] qsub (columnEntry true grid horizon U V data y)
    (qmul (radiusPoint (monus v u*scalarAt h.largeBase y) (monus (v*scalarAt h.largeBase y) (u*scalarAt h.smallBase y)))
      (columnEntry false grid horizon U V data y)) ≐ _
  rw [high,low]
  exact (qsub_congr pos ((qmul_congr (.eqRefl F) neg).eqTrans (commute_nested F C (qmul Z J)))).eqTrans
    (multiplication_difference C Z (qmul F (qmul Z J)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryFactors
