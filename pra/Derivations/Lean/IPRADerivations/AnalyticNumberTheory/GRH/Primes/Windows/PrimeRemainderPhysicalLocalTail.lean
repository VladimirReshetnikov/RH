import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalQuotientTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalGermScale

/-! A single actual local jet at the physical center g/a³ serves all of
the independently spaced points g/a³+j/S. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalLocalTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul qzero canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalTranslation (translated ascending_constant evaluate_congr)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity qmul_add)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianEuclideanResidualRadius (coefficientBounds)
open PrimeRemainderGermDerivative (coefficientCap numerator_coefficients denominator_coefficients)
open PrimeRemainderPhysicalGermScale (numeratorInput denominatorInput normalizedSample meshThreshold
  scaledValue scaledJetAt scaled_jet_zero_value sample_physical_offset linear_factor_coefficients
  linear_factor_center linear_factor_length)
open PrimeRemainderShiftedQuotientJet (shiftDenominator shifted_denominator_lower)
open PrimeRemainderLocalQuotientTail (localTable local_table_length localThreshold localTailCap
  local_denominator_floor local_quotient_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_congr {p p' q q' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] GaussianRationalQuotientPerturbation.quotient p q ≐
      GaussianRationalQuotientPerturbation.quotient p' q' := by
  have iv : Γ ⊢[PRAAx] GaussianRationalReciprocal.reciprocal q ≐ GaussianRationalReciprocal.reciprocal q' := by
    ipra_congr (GaussianRationalReciprocal.reciprocal (var 0) : PTm 1) with [hq]
      using [GaussianRationalReciprocal.subst_reciprocal]
  exact qmul_congr hp iv

def canceledNumerator (P Q dP dQ B : PTm n) : PTm n :=
  PrimeRemainderGermPolynomial.numerator (numeratorInput P dP) (denominatorInput Q dQ B) (succ dP) (succ dQ)

def canceledDenominator (Q dQ B : PTm n) : PTm n :=
  PrimeRemainderGermPolynomial.denominator (denominatorInput Q dQ B) (succ dQ)

def normalizedLocalPoint (B a g S j : PTm n) : PTm n :=
  qadd (normalizedSample B a g) (radiusPoint (j*B) S)

def physicalPoint (a g S j : PTm n) : PTm n :=
  qadd (radiusPoint g (pw a (num 3))) (radiusPoint j S)

/-- The local normalized query reads back exactly the original physical
center and the independent increment j/S. -/
theorem physical_point_readback (B a g S j : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (radiusPoint one B) (normalizedLocalPoint B a g S j) ≐ physicalPoint a g S j := by
  have inc : Γ ⊢[PRAAx] qmul (radiusPoint one B) (radiusPoint (j*B) S) ≐ radiusPoint j S :=
    (radius_multiply one B (j*B) S hB hS).eqTrans
      ((radius_congr (one_mul _) (mul_comm B S)).eqTrans
        (GaussianEulerIncompleteFactorialDenominator.radius_rescale j S B hS hB))
  exact (qmul_add (radiusPoint one B) (normalizedSample B a g) (radiusPoint (j*B) S)).eqTrans
    (qadd_congr (sample_physical_offset B a g hB ha) inc)

private theorem half_increment (B S j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (radiusPoint one two) (radiusPoint (j*(two*B)) S) ≐ radiusPoint (j*B) S := by
  have h2 : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  exact (radius_multiply one two (j*(two*B)) S h2 hS).eqTrans
    ((radius_congr (by ipra_ring : Γ ⊢[PRAAx] one*(j*(two*B)) ≐ (j*B)*two) (mul_comm two S)).eqTrans
      (GaussianEulerIncompleteFactorialDenominator.radius_rescale (j*B) S two hS h2))

/-- The same coefficient table serves all fine points around the fixed
positive physical center g/a³. -/
def physicalLocalTable (P Q dP dQ B a g K : PTm n) : PTm n :=
  localTable (canceledNumerator P Q dP dQ B) (canceledDenominator Q dQ B)
    (succ dP+succ dQ) (succ (succ dQ)) (normalizedSample B a g) K

/-- The stored Taylor polynomial takes the physical increment as input. -/
def physicalLocalTruncation (P Q dP dQ B a g K : PTm n) : PTm n :=
  scaled (dilated (physicalLocalTable P Q dP dQ B a g K) (pred (succ K)) (radiusPoint (two*B) one))
    (radiusPoint B one)

theorem local_truncation_length (P Q dP dQ B a g K : PTm n) :
    Γ ⊢[PRAAx] length (physicalLocalTruncation P Q dP dQ B a g K) ≐ succ K :=
  (scaled_length _ _).eqTrans ((dilated_length _ _ _).eqTrans (congrSucc (pred_succ K)))

/-- Evaluating the polynomial at j/S means evaluating the same actual
computed table at the normalized fine increment j·2B/S. -/
theorem local_truncation_evaluation (P Q dP dQ B a g K S j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] evaluate (physicalLocalTruncation P Q dP dQ B a g K) (radiusPoint j S) ≐
      qmul (radiusPoint B one) (evaluate (physicalLocalTable P Q dP dQ B a g K) (radiusPoint (j*(two*B)) S)) := by
  let T := physicalLocalTable P Q dP dQ B a g K
  let d := pred (succ K)
  let r := radiusPoint (two*B) one
  let w := radiusPoint j S
  let e := radiusPoint (j*(two*B)) S
  have len : Γ ⊢[PRAAx] length T ≐ succ d := local_table_length _ _ _ _ _ _
  have node : Γ ⊢[PRAAx] qmul r w ≐ e :=
    (radius_multiply (two*B) one j S (le_refl one) hS).eqTrans
      (radius_congr (mul_comm (two*B) j) (one_mul S))
  exact (evaluation_linearity (dilated T d r) (radiusPoint B one) w).eqTrans
    (qmul_congr (.eqRefl _) ((dilation_evaluation T d r w len).eqTrans (evaluate_congr (.eqRefl T) node)))

def fineThreshold (M D B : PTm n) : PTm n :=
  (two*B)*localThreshold (coefficientCap (M+M)) (two*(D*D))

def fineTailCap (M D B j K : PTm n) : PTm n :=
  B*localTailCap (coefficientCap (M+M)) (two*(D*D)) K (j*(two*B))

/-- The coarse-center radius and the fine-step radius are independent.
The latter controls the explicit order-(K+1) remainder at j/S. -/
theorem physical_local_tail (P Q dP dQ B a g S j M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (kp : Γ ⊢[PRAAx] le K (succ dP+succ dQ)) (kq : Γ ⊢[PRAAx] le K (succ (succ dQ)))
    (centerPay : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3)))
    (finePay : Γ ⊢[PRAAx] le (j*fineThreshold M D B) S) :
    let w := normalizedLocalPoint B a g S j
    let h := radiusPoint j S
    Γ ⊢[PRAAx] lower (evaluate (canceledDenominator Q dQ B) w) one (two*(two*(D*D))) ⋏
      distanceBounded (scaledJetAt P Q dP dQ B w K zero) (evaluate (physicalLocalTruncation P Q dP dQ B a g K) h)
        (fineTailCap M D B j K) (pw S (succ K)) := by
  intro w h
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let p := canceledNumerator P Q dP dQ B
  let q := canceledDenominator Q dQ B
  let pD := succ dP+succ dQ
  let qD := succ (succ dQ)
  let z := normalizedSample B a g
  let v := radiusPoint (j*(two*B)) S
  let A := coefficientCap (M+M)
  let C := D*D
  let I := two*C
  let R := shiftDenominator A C
  let F := localThreshold A I
  let L := pw a (num 3)
  have h2 : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have hC := positive_product D D hD hD
  have hI := positive_product two C h2 hC
  have e8 : Γ ⊢[PRAAx] le two (num 8) := le_of_eq_add (d := num 6) (by ipra_ring)
  have twoR : Γ ⊢[PRAAx] le two R :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (Common.mul_le_mul e8 hC) (Common.one_le_succ A))
  have hR := le_trans h2 twoR
  have hL := pw_one_le ha (num 3)
  have cp : Γ ⊢[PRAAx] le ((g*B)*R) (one*L) := le_congr (mul_assoc g B R).eqSymm (one_mul L).eqSymm centerPay
  have cb := bounded_radius_mono _ _ _ _ _ hL hR cp (radius_bounded (g*B) L hL)
  have cz : Γ ⊢[PRAAx] canonical z := GaussianRationalHorner.ofGaussian_canonical _ _ hL
  have half := bounded_radius_mono_den h2 twoR cb
  have lx : Γ ⊢[PRAAx] length X ≐ succ (succ dP) := linear_factor_length _ _ _
  have ly : Γ ⊢[PRAAx] length Y ≐ succ (succ dQ) := linear_factor_length _ _ _
  have lpn : Γ ⊢[PRAAx] length p ≐ succ pD := PrimeRemainderGermPolynomial.numerator_length _ _ _ _
  have lqn : Γ ⊢[PRAAx] length q ≐ succ qD := PrimeRemainderGermPolynomial.denominator_length _ _
  have bx : Γ ⊢[PRAAx] coefficientBounds X (M+M) :=
    linear_factor_coefficients P dP _ M lp hp GaussianRationalReciprocal.qone_bounded
  have inv := bounded_radius_mono_den (le_refl one) hB (radius_bounded one B hB)
  have by' : Γ ⊢[PRAAx] coefficientBounds Y (M+M) := linear_factor_coefficients Q dQ _ M lq hq inv
  have bp : Γ ⊢[PRAAx] coefficientBounds p A := numerator_coefficients X Y _ _ _ lx ly bx by'
  have bq : Γ ⊢[PRAAx] coefficientBounds q A := denominator_coefficients Y _ _ ly by'
  have y0 : Γ ⊢[PRAAx] lower (evaluate Y qzero) one D :=
    lower_congr (linear_factor_center Q dQ (radiusPoint one B) lq).eqSymm (.eqRefl _) (.eqRefl _) h0
  have q0 : Γ ⊢[PRAAx] lower (evaluate q qzero) one C :=
    PrimeRemainderGermPolynomial.denominator_floor_at_zero Y (succ dQ) D ly hD y0
  have qAt := shifted_denominator_lower q qD z A C lqn bq hC q0 cz cb
  have qCenter : Γ ⊢[PRAAx] lower (evaluate q z) one I :=
    lower_congr ((exponent_inside (translated q qD z) qD zero (zero_le _)).eqTrans (ascending_constant q qD z))
      (.eqRefl _) (.eqRefl _) qAt
  have cv : Γ ⊢[PRAAx] canonical v := GaussianRationalHorner.ofGaussian_canonical _ _ hS
  have vb : Γ ⊢[PRAAx] bounded v (j*(two*B)) S := radius_bounded _ _ hS
  have fp : Γ ⊢[PRAAx] le ((j*(two*B))*F) S := le_congr (mul_assoc j (two*B) F).eqSymm (.eqRefl _) finePay
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hI) (Common.one_le_succ _)
  have vSmall : Γ ⊢[PRAAx] bounded v one F :=
    bounded_radius_mono _ _ _ _ _ hS hF (le_congr (.eqRefl _) (one_mul S).eqSymm fp) vb
  have sample : Γ ⊢[PRAAx] qadd z (qmul (radiusPoint one two) v) ≐ w :=
    qadd_congr (.eqRefl z) (half_increment B S j hS)
  have pf := local_denominator_floor q qD z v A I lqn bq cz half hI qCenter cv vSmall
  have dFloor := lower_congr (evaluate_congr (.eqRefl q) sample) (.eqRefl _) (.eqRefl _) pf
  have t := local_quotient_tail p q pD qD z K v A I (j*(two*B)) S lpn lqn bp bq cz half hI qCenter kp kq hS cv vb fp
  let T := physicalLocalTable P Q dP dQ B a g K
  have replaced := distance_congr (quotient_congr (evaluate_congr (.eqRefl p) sample) (evaluate_congr (.eqRefl q) sample))
    (.eqRefl (evaluate T v)) (.eqRefl _) (.eqRefl _) t
  have scaled := GaussianRationalRoundedPower.distance_mul_left_one (pw_one_le hS (succ K))
    (radius_bounded B one (le_refl _)) replaced
  have f := (scaled_jet_zero_value (Γ := Γ) P Q dP dQ B w K).eqSymm
  exact .andI dFloor (distance_congr f (local_truncation_evaluation P Q dP dQ B a g K S j hS).eqSymm
    (.eqRefl _) (.eqRefl _) scaled)


private theorem fine_cap_mono (M D B K : PTm n) {j J : PTm n} (h : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] le (fineTailCap M D B j K) (fineTailCap M D B J K) := by
  unfold fineTailCap localTailCap PrimeRemainderComputedQuotientTail.tailCap
  exact Common.mul_le_mul (le_refl _) (Common.mul_le_mul (le_refl _)
    (Common.mul_le_mul (le_refl _) (pw_le_pw (succ K) (Common.mul_le_mul h (le_refl (two*B))))))

/-- The farthest fine offset pays for one uniform error bound at every
earlier exact node of the same local polynomial. -/
theorem physical_local_tail_block (P Q dP dQ B a g S j J M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (kp : Γ ⊢[PRAAx] le K (succ dP+succ dQ)) (kq : Γ ⊢[PRAAx] le K (succ (succ dQ)))
    (centerPay : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j J) (finePay : Γ ⊢[PRAAx] le (J*fineThreshold M D B) S) :
    let w := normalizedLocalPoint B a g S j
    let h := radiusPoint j S
    Γ ⊢[PRAAx] lower (evaluate (canceledDenominator Q dQ B) w) one (two*(two*(D*D))) ⋏
      distanceBounded (scaledJetAt P Q dP dQ B w K zero) (evaluate (physicalLocalTruncation P Q dP dQ B a g K) h)
        (fineTailCap M D B J K) (pw S (succ K)) := by
  have step := physical_local_tail P Q dP dQ B a g S j M D K lp lq hp hq hB ha hS hD h0 kp kq centerPay
    (le_trans (Common.mul_le_mul hj (le_refl (fineThreshold M D B))) finePay)
  exact .andI step.andE₁ (GaussianRationalDistanceOrder.distance_radius_mono_same (pw_one_le hS (succ K))
    (fine_cap_mono M D B K hj) step.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalLocalTail
