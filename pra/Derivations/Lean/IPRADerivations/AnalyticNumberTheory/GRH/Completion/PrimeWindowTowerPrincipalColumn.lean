import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentProduct

/-!
# The principal Euler prefix near one against the pole and the regular logarithmic derivative

`source q J k` is the scheduled Taylor table of the pole-corrected principal function
`G(s) = (s-1)·L(s, χ₀)` of the level `q`. The vertex is `z = centeredVertex J b H a j`, the
centered coordinate of `s = a/b + i·(j/b - H)`; the pole is `c = centeredVertex J one zero one zero`.

* `outsideAxis b H a j g` states that the vertex is at distance at least `1/g` from `1`:
  `b² ≤ g²·((a-b)² + (j-b·H)²)`. It is the counterpart of `RetainedAxisGridDistance.withinAxis`.
* `principalModel q J k z` is `1/(z-c) - G'(z)/G(z)`.
* `principal_column_at_vertex`: at a vertex in the disk of radius `1/N` about `1`
  (`collarScale q J ≤ N`), at distance at least `1/g` from `1`, with a gap `R` for the real part
  (`a/b ≥ 1 + 1/R`), the principal Euler prefix
  `eulerPrefix q p K p a b j (b·H) b X zero = Σ_{t ≤ X, gcd(t,q)=1} Λ(t)·t^(-s)` at the gap cutoff
  `X = cutoff R t` is within

      (192·q + 512·q²·derivativeCap q J) / 2^l + 48·q / 2^r

  of `principalModel q J (reportStage q J u) z`.

The hypotheses are the geometric conditions on the vertex and inequalities between terms: the
stage `u`, the phase clock `p` and the weight clock `K` are above explicit floors, the auxiliary
real step `1/D` and the cutoff exponent `B` (`X ≤ 2^B`, `B ≤ D`) satisfy the four inequalities of
`PrimeWindowTowerPrincipalSlope.derivative_against_raw_slope_at`, and the cutoff is above the
threshold of `PrincipalRightVaryingMomentProduct.prefix_product_against_logHead`. No hypothesis
concerns a value of the source or of a prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalColumn

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq scale eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (bounded_radius_mono_den bounded_radius_mono_one unit
  unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul represents
  represents_congr represents_rescale)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_represents)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (difference_chain)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_scale im_scale)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrimeRemainderRetainedRealChart (forward_chart_guard)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightUniformDerivative (derivativeCap scheduled_derivative_bounded)
open PrincipalRightVaryingMomentProduct (phaseClock prefix_product_against_logHead)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RetainedAxisGridDistance (axisDisplacement withinAxis distance_to_axis)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerLogTail (rate mass)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)
open PrimeWindowTowerPrincipalGuard (principal_guard)
open PrimeWindowTowerPrincipalQuotient (euler_against_pole_model)
open PrimeWindowTowerPrincipalSlope (derivative_against_raw_slope_at forwardVertex
  forward_increment_at)
open PrimeWindowTowerPrincipalValue (report_against_raw_product_at tailCost witnessLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The vertex `i/S + i·(j/S - H)` is at distance at least `1/g` from `1`. -/
def outsideAxis (S H i j g : PTm n) : Fm PTm n :=
  le (S*S) ((g*g)*normSq (axisDisplacement S H i j))

/-- The pole minus the regular logarithmic derivative: `1/(z-c) - G'(z)/G(z)` for the scheduled
Taylor table of the pole-corrected principal function of the level `q` at the stage `k`. -/
def principalModel (q J k z : PTm n) : PTm n :=
  qsub (reciprocal (qsub z (centeredVertex J one zero one zero)))
    (quotient (GaussianRationalHornerDerivative.evaluate (source q J k) z)
      (evaluate (source q J k) z))

/-- The displacement of a vertex from the pole is represented by the integer displacement on the
mesh. -/
theorem displacement_represents (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents
      (qsub (centeredVertex J S H i j) (centeredVertex J one zero one zero))
      (axisDisplacement S H i j) S := by
  let z := centeredVertex J one zero one zero
  let w := centeredVertex J S H i j
  let a := vertexNumerator J S H i j
  let b := scale S (vertexNumerator J one zero one zero)
  let r := axisDisplacement S H i j
  have bz : Γ ⊢[PRAAx] represents z b S :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul _)
      (represents_rescale _ _ _ S (centered_vertex_represents J one zero one zero (le_refl _)))
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a b) r := by
    apply equal_of_values
    · dsimp only [b]
      rw [re_sub,re_scale]
      dsimp only [a,r,axisDisplacement,vertexNumerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · dsimp only [b]
      rw [im_sub,im_scale]
      dsimp only [a,r,axisDisplacement,vertexNumerator]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact represents_congr (.eqRefl _) same (.eqRefl _) (qsub_represents w z a b S hS
    (centered_vertex_represents J S H i j hS) bz)

/-- A vertex outside the disk of radius `1/g` has displacement at least `1/g` from the pole. -/
theorem displacement_lower (J S H i j g : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hg : Γ ⊢[PRAAx] le one g) (apart : Γ ⊢[PRAAx] outsideAxis S H i j g) :
    Γ ⊢[PRAAx] lower (qsub (centeredVertex J S H i j) (centeredVertex J one zero one zero))
      one g :=
  lower_from_representation _ _ S one g hS hg (displacement_represents J S H i j hS)
    (le_congr (by ipra_ring) (.eqRefl _) apart)

/-- **The principal column at a vertex near one.** -/
theorem principal_column_at_vertex (q J u steps K p b H a j R t D B s l r N g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hgap : Γ ⊢[PRAAx] gap R a b)
    (hg : Γ ⊢[PRAAx] le one g) (apart : Γ ⊢[PRAAx] outsideAxis b H a j g)
    (hN : Γ ⊢[PRAAx] le (collarScale q J) N) (near : Γ ⊢[PRAAx] withinAxis b H a j N)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hXB : Γ ⊢[PRAAx] le (cutoff R t) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hls : Γ ⊢[PRAAx] le l s)
    (hu₀ : Γ ⊢[PRAAx] le (queryStage q J s a j (b*H)) u)
    (hu₁ : Γ ⊢[PRAAx] le (queryStage q J s (a*D+b) (j*D) ((b*D)*H)) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost (one+one) R*unit s) (unit t))
    (hN₀ : Γ ⊢[PRAAx] le (cutoff R t) (length q J (witnessLength s q J a j (b*H)) steps))
    (hN₁ : Γ ⊢[PRAAx] le (cutoff R t)
      (length q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps))
    (hp₀ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J a j (b*H)) steps a b j (b*H) b) p)
    (hp₁ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps (a*D+b) (b*D) (j*D)
        ((b*D)*H) (b*D)) p)
    (hK₀ : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength s q J a j (b*H)) p b) K)
    (hK₁ : Γ ⊢[PRAAx] le
      (weightFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) p (b*D)) K)
    (hKstep : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p b D) K)
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit l) (two*unit s))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*cutoff R t+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit l)
      (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit l) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError q J*unit l) D)
    (payFloor : Γ ⊢[PRAAx] le (num 4*(two*poleDenominator q)) (unit l))
    (hXe : Γ ⊢[PRAAx] le (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit r))
      (cutoff R t))
    (hpe : Γ ⊢[PRAAx] le (phaseClock r (cutoff R t)) p)
    (hKe : Γ ⊢[PRAAx] cutoffClocks (cutoff R t) K p a b j (b*H) b) :
    let X := cutoff R t
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q p K p a b j (b*H) b X zero)
      (principalModel q J (reportStage q J u) z)
      ((num 12*(two*poleDenominator q)+
          derivativeCap q J*((two*poleDenominator q)*poleDenominator q*num 4))*unit r+
        ((two*poleDenominator q)*num 3)*unit l)
      (unit l*unit r) := by
  intro X z
  let c := centeredVertex J one zero one zero
  let k := reportStage q J u
  let T := b*D
  let z' := forwardVertex J b H a j D
  let x := qsub z c
  let h := radiusPoint one D
  let W := rawHead X q K p a b j (b*H) b
  let M := logHead X q K p a b j (b*H) b
  let E := eulerPrefix q p K p a b j (b*H) b X zero
  let B₀ := poleDenominator q
  have hB₀ : Γ ⊢[PRAAx] le one B₀ := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hb hD
  have hba : Γ ⊢[PRAAx] le b a := le_of_lt ha
  have a4 : Γ ⊢[PRAAx] le a (num 4*b) := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans hba (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have hH' : Γ ⊢[PRAAx] le H (J+num 8) := le_trans hH (le_add_left (num 8) J)
  have hNpos : Γ ⊢[PRAAx] le one N :=
    le_trans (positive_product _ _ hB₀ (Common.one_le_succ _)) hN
  have hx1 : Γ ⊢[PRAAx] bounded x one one :=
    bounded_radius_mono_den (le_refl one) hNpos (distance_to_axis J b H a j N hb hNpos near)
  have hx : Γ ⊢[PRAAx] lower x one g := displacement_lower J b H a j g hb hg apart
  have hC₀ : Γ ⊢[PRAAx] bounded x (one+one) one :=
    bounded_radius_mono_one (le_add_right one one) hx1
  have shift : Γ ⊢[PRAAx] qsub z' c ≐ qadd x h :=
    (difference_chain z' z c).eqSymm.eqTrans
      ((qadd_congr (forward_increment_at J b H a j D hb hD) (.eqRefl x)).eqTrans
        (qadd_commutative h x))
  have hh : Γ ⊢[PRAAx] bounded h one one :=
    bounded_radius_mono_den (le_refl one) hD (radius_bounded one D hD)
  have hC₁ : Γ ⊢[PRAAx] bounded (qsub z' c) (one+one) one :=
    bound_congr shift.eqSymm (.eqRefl _) (.eqRefl _) (bounded_sum_one hx1 hh)
  have futureGap : Γ ⊢[PRAAx] gap R (a*D+b) T := by
    have step := mul_le_mul_right D hgap.andE₂
    exact .andI (le_trans (mul_le_mul_right D hba) (le_add_right (a*D) b))
      (le_trans (le_congr (show Γ ⊢[PRAAx] succ R*b*D ≐ succ R*(b*D) by ipra_ring) (.eqRefl _)
        step)
        (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] R*a*D+R*b ≐ R*(a*D+b) by ipra_ring)
          (le_add_right (R*a*D) (R*b))))
  have chart0 := report_against_raw_product_at s q J u steps K p b H a j R t (one+one) hq hb hba
    a4 hj hH hP hR hgap hC₀ hu₀ hshell hN₀ hp₀ hK₀
  have chart1 := report_against_raw_product_at s q J u steps K p T H (a*D+b) (j*D) R t (one+one)
    hq hT (le_trans (mul_le_mul_right D hba) (le_add_right (a*D) b))
    (forward_chart_guard a b D h3 hD)
    (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] two*(b*H)*D ≐ two*((b*D)*H) by ipra_ring)
      (mul_le_mul_right D hj))
    hH hP hR futureGap hC₁ hu₁ hshell hN₁ hp₁ hK₁
  have xCap : Γ ⊢[PRAAx] bounded x (num 3) one :=
    bounded_radius_mono_one (Common.one_le_succ two) hx1
  have der := derivative_against_raw_slope_at q J k K p b H a j D B X s l hq hb hba h3 hj hH' hD
    hP hXB hBD hKstep xCap chart0 chart1 payValue payDelta logPay meshPay
  have guard := principal_guard q J u b H a j N hq hb hH' half a4 hj hN near
  have zIn : Γ ⊢[PRAAx] bounded z (PrincipalRightUniformDerivative.innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J b H a j hb half a4
      (le_congr (.eqRefl _) (by ipra_ring) hj) hH'
  have capD := scheduled_derivative_bounded q J k z hq zIn
  have val := distance_radius_mono_den (unit_positive l) (unit_monotone hls) chart0
  have euler := prefix_product_against_logHead r q K p a b j (b*H) b X hq hb ha hb hXe hpe hKe
  have hE : Γ ⊢[PRAAx] canonical E := sum_canonical _ _ _
  exact euler_against_pole_model (evaluate (source q J k) z)
    (GaussianRationalHornerDerivative.evaluate (source q J k) z) x W M E B₀ (derivativeCap q J) g
    (num 4) (num 12) (unit l) (num 3) (unit r) hB₀ hg (unit_positive l) (unit_positive r)
    guard.andE₁ capD hx hx1 hE val der payFloor euler

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalColumn
