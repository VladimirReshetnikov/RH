import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEuler

/-! Join the two literal prime-entry columns and read the exact harmonic
factorials at the common variable root-weight observation. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryResidue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open ComplexQuarticVariation (weight)
open GammaEulerMesh (factorial_positive factorial_quotient)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_represents)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianNameArithmetic (product_distance)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (canonical canonical_unique ofGaussian_canonical positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalTravelScaling (diagonal_point)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderEulerWeightReadback (mangoldt_at_factorial)
open PrimeRemainderHarmonicBound (twistedResidue)
open PrimeRemainderRationalEntryRoot (sampledEntry)
open PrimeRemainderVariableFiniteEuler (entryWeight)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open RetainedEulerWeightedProduct (logWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subtract_factor (Y b m : PTm n) (hB : Γ ⊢[PRAAx] le one (b+m))
    (hY : Γ ⊢[PRAAx] canonical Y) :
    Γ ⊢[PRAAx] qsub Y (qmul (radiusPoint m (b+m)) Y) ≐ qmul (radiusPoint b (b+m)) Y := by
  let D := b+m
  let P := radiusPoint m D
  let Q := radiusPoint b D
  have sum : Γ ⊢[PRAAx] qadd P Q ≐ qone :=
    (radius_add_same m b D hB).eqTrans
      ((radius_congr (add_comm m b) (.eqRefl D)).eqTrans (diagonal_point D hB))
  have diff : Γ ⊢[PRAAx] qsub qone P ≐ Q :=
    (qsub_congr sum.eqSymm (.eqRefl P)).eqTrans (qadd_sub_cancel P Q (ofGaussian_canonical _ _ hB))
  have left : Γ ⊢[PRAAx] qmul qone Y ≐ Y :=
    (qmul_commutative qone Y).eqTrans (qmul_one_right Y hY)
  exact (qsub_congr left.eqSymm (.eqRefl _)).eqTrans
    ((right_product_difference qone P Y).eqSymm.eqTrans (qmul_congr diff (.eqRefl Y)))

/-- The two exact signed entry factors share the same Euler observation.
Their combined analytic multiplier is b/(b+m). -/
theorem signed_entry_against_observation (Z Y J V b m E F G M D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one (b+m))
    (hZ : Γ ⊢[PRAAx] canonical Z) (hY : Γ ⊢[PRAAx] canonical Y)
    (hZn : Γ ⊢[PRAAx] bounded Z one one) (hYn : Γ ⊢[PRAAx] bounded Y M one)
    (hV : Γ ⊢[PRAAx] bounded V one one)
    (entry : Γ ⊢[PRAAx] distanceBounded Z Y E D) (factor : Γ ⊢[PRAAx] distanceBounded J qone F D)
    (rate : Γ ⊢[PRAAx] distanceBounded V (radiusPoint m (b+m)) G D) :
    Γ ⊢[PRAAx] distanceBounded (qsub Z (qmul V (qmul Z J)))
      (qmul (radiusPoint b (b+m)) Y) (E+(F+E+M*G)) D := by
  let N := qmul Z J
  let K := radiusPoint m (b+m)
  have first : Γ ⊢[PRAAx] distanceBounded N Z F D :=
    distance_congr (.eqRefl N) (qmul_one_right Z hZ) (one_mul F) (.eqRefl D)
      (distance_mul_left_one hD hZn factor)
  have both := distance_triangle_same _ _ _ _ _ _ hD first entry
  have mult := product_distance N Y V K (F+E) G D one M hD both rate hV hYn
  have neg := distance_congr (qmul_commutative N V) (qmul_commutative Y K)
    (congrAdd (Common.mul_one_right (F+E)) (.eqRefl _)) (.eqRefl _) mult
  exact distance_congr (.eqRefl _) (subtract_factor Y b m hB hY) (.eqRefl _) (.eqRefl _)
    (difference_distance Z Y (qmul V N) (qmul K Y) E (F+E+M*G) D hD entry neg)

/-- The original factorials and reciprocal integer factor clear at
any variable strict-right root rate, preserving the exact original selector. -/
theorem cleared_entry (d q N L l K b m t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (htN : Γ ⊢[PRAAx] le t N)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*t) L) :
    let H := fact N
    let F := fact L
    let B := twistedResidue d q t
    let W := Lam wt t (pairT (GammaEulerConstantName.mesh l) F)
    let C := B*W*quo H t
    Γ ⊢[PRAAx] qmul (radiusPoint C (H*F)) (sampledEntry K b m t) ≐
      qmul (radiusPoint B one) (entryWeight l K (b+m) b t) := by
  intro H F B W C
  let D := H*F
  let R := weight K (b+m) b t
  let Z := radiusPoint t one
  let T := radiusPoint C D
  let A := radiusPoint B one
  let S := radiusPoint W F
  have hH : Γ ⊢[PRAAx] le one H := factorial_positive N
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH hF
  have product : Γ ⊢[PRAAx] C*t ≐ (B*W)*H :=
    (by dsimp only [C]; ipra_ring : Γ ⊢[PRAAx] C*t ≐ (B*W)*(t*quo H t)).eqTrans
      (congrMul (.eqRefl _) (factorial_quotient t N ht htN))
  have left : Γ ⊢[PRAAx] qmul T Z ≐ radiusPoint (B*W) F :=
    ((radius_multiply C D t one hD (le_refl one)).eqTrans
      (radius_congr product ((Common.mul_one_right D).eqTrans (mul_comm H F)))).eqTrans
        (radius_rescale (B*W) F H hF hH)
  have cleared : Γ ⊢[PRAAx] S ≐ logWeight l t :=
    (canonical_unique _ _ _ F (ofGaussian_canonical _ _ hF) (embed_canonical _) hF
      (radius_represents W F hF) (embed_from_representation _ _ _ (fraction_represents W F hF))).eqTrans
        (mangoldt_at_factorial l t L hL)
  have right : Γ ⊢[PRAAx] qmul A S ≐ radiusPoint (B*W) F :=
    (radius_multiply B one W F (le_refl one) hF).eqTrans (radius_congr (.eqRefl _) (one_mul F))
  exact (qmul_associative T Z R).eqSymm.eqTrans ((qmul_congr (left.eqTrans right.eqSymm) (.eqRefl R)).eqTrans
    ((qmul_associative A S R).eqTrans (qmul_congr (.eqRefl A) (qmul_congr cleared (.eqRefl R)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryResidue
