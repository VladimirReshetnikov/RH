import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDirichletInverseLower

/-!
# The defect of a scheduled table on a disk about the pole

The pole is `c = centeredVertex J one zero one zero`, the centered coordinate of `s = 1`. For a
scheduled table `V` the defect at a Gaussian rational `z` is `1 - V(z)/V(c)`. The reciprocal table
of `PrimeWindowTowerModelReciprocal` converges where the defect is at most `1/2`.

* `defect_of_increment`: if `|v₀| ≥ 1/G`, `|v - v₀| ≤ A/B` and `2·A·G ≤ B`, then
  `|1 - v/v₀| ≤ 1/2`.
* `lower_of_defect`: if `|1 - v·r| ≤ 1/2` and `|r| ≤ G`, then `|v| ≥ 1/(2·G)`.
* `pole_vertex`: the pole is also the vertex `centeredVertex J one one one one`.
* `scheduled_pole_guard`: for a nonprincipal ordinal `o < count (M^e)`, with `M^e ≤ N^A` and
  `guardThreshold M A ≤ N`, the scheduled value at the pole is at least `1/N` in absolute value.
* `scheduled_defect`, `scheduled_lower`: for every canonical `z` with `|z - c| ≤ 1/R`, where
  `R ≥ scheduledRadius (M^e) N = 16·derivativeCap(M^e)·N + 2·inverseRadius(M^e)`, the defect of the
  nonprincipal table `tableAt q o J k (coefficientPrecisionFor q J k)` is at most `1/2` and the
  value is at least `1/(2·N)`.
* `principal_pole_guard`, `principal_defect`, `principal_lower`: the same for the pole-corrected
  principal source `source M J (reportStage M J u)`, with `R ≥ principalRadius M J =
  2·valueCap M J·8·M + 2`: the defect is at most `1/2` and the value is at least `1/(16·M)`.

The radii do not depend on the stage of the table. The point `z` is an arbitrary canonical
Gaussian rational of the disk, not a vertex of a prescribed mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelDefect

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_code normSq_one oneCode eval_re_code eval_im_code)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono_same distance_symmetric)
open GaussianRationalHorner (canonical canonical_pair canonical_unique evaluate positive_product
  qmul represents_congr)
open GaussianRationalLowerBounds (inverse_bound lower lower_congr lower_from_representation
  reciprocal_identity_of_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left qone reciprocal)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootAlgebra (equal_of_values)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative (centerValue reportLength reportStage
  report_length_large)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrimeWindowNearOneCoordinates (exact_vertex)
open PrimeWindowNearOneDerivativeBound (inverseRadius)
open PrimeWindowTowerGuard (guardStage guardThreshold scheduled_guard)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RationalNormalForm (normalize_well_formed)
open RetainedAxisGridDistance (axisDisplacement withinAxis)
open RetainedTaylorEvaluationName (clock scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Scalars -/

/-- **The defect from an increment.** If `|v₀| ≥ 1/G`, `|v - v₀| ≤ A/B` and `2·A·G ≤ B`, then
`|1 - v/v₀| ≤ 1/2`. -/
theorem defect_of_increment (v v₀ G A B : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (hB : Γ ⊢[PRAAx] le one B) (guard : Γ ⊢[PRAAx] lower v₀ one G)
    (inc : Γ ⊢[PRAAx] distanceBounded v v₀ A B) (pay : Γ ⊢[PRAAx] le (two*(A*G)) B) :
    Γ ⊢[PRAAx] bounded (qsub qone (qmul v (reciprocal v₀))) one two := by
  let r := reciprocal v₀
  have unit : Γ ⊢[PRAAx] qmul r v₀ ≐ qone :=
    (qmul_commutative r v₀).eqTrans (reciprocal_identity_of_lower v₀ one G (le_refl one) hG guard)
  have inv : Γ ⊢[PRAAx] bounded r G one := inverse_bound v₀ one G (le_refl one) hG guard
  have shape : Γ ⊢[PRAAx] qmul r (qsub v₀ v) ≐ qsub qone (qmul v r) :=
    (multiplication_difference r v₀ v).eqSymm.eqTrans (qsub_congr unit (qmul_commutative r v))
  have product : Γ ⊢[PRAAx] bounded (qmul r (qsub v₀ v)) (G*A) B :=
    bounded_product_one_left hB inv (distance_symmetric v v₀ A B hB inc)
  exact bound_congr shape (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ one two hB Common.one_le_two
      (le_congr (by ipra_ring) (one_mul B).eqSymm pay) product)

/-- `|1| ≥ 2/2`. -/
theorem one_lower : Γ ⊢[PRAAx] lower (qone : PTm n) (one+one) two :=
  lower_from_representation qone oneCode one (one+one) two (le_refl one) Common.one_le_two
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
    (le_congr (by ipra_ring)
      ((congrMul (.eqRefl (two*two)) normSq_one).eqTrans (by ipra_ring)).eqSymm
      (le_refl (num 4)))

/-- **The lower bound from the defect.** If `|1 - v·r| ≤ 1/2` and `|r| ≤ G`, then
`|v| ≥ 1/(2·G)`. -/
theorem lower_of_defect (v r G : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (small : Γ ⊢[PRAAx] bounded (qsub qone (qmul v r)) one two)
    (hr : Γ ⊢[PRAAx] bounded r G one) : Γ ⊢[PRAAx] lower v one (two*G) :=
  GaussianDirichletInverseLower.left_factor v r one two G Common.one_le_two hG
    (lower_after_error qone (qmul v r) one one two (le_refl one) Common.one_le_two one_lower
      small) hr

/-! ## The pole as a vertex -/

/-- The pole `centeredVertex J one zero one zero` is a canonical Gaussian rational. -/
theorem pole_canonical (J : PTm n) :
    Γ ⊢[PRAAx] canonical (centeredVertex J one zero one zero) :=
  canonical_pair _ _ (normalize_well_formed _ _ (le_refl one))
    (normalize_well_formed _ _ (le_refl one))

/-- The pole is the vertex with the indices `(1, 1)` of the mesh of denominator `1` and height
`1`. -/
theorem pole_vertex (J : PTm n) :
    Γ ⊢[PRAAx] centeredVertex J one one one one ≐ centeredVertex J one zero one zero := by
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (vertexNumerator J one zero one zero)
      (vertexNumerator J one one one one) := by
    apply equal_of_values
    · dsimp only [vertexNumerator]
      rw [eval_re_code,eval_re_code]
    · dsimp only [vertexNumerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _
    (canonical_pair _ _ (normalize_well_formed _ _ (le_refl one))
      (normalize_well_formed _ _ (le_refl one)))
    (pole_canonical J) (le_refl one) (centered_vertex_represents J one one one one (le_refl one))
    (represents_congr (.eqRefl _) same (.eqRefl _)
      (centered_vertex_represents J one zero one zero (le_refl one)))

/-- The vertex `(1, 1)` of the mesh of denominator `1` and height `1` lies in every disk about
`1`. -/
theorem pole_within (N : PTm n) : Γ ⊢[PRAAx] withinAxis one one one one N := by
  have norm : Γ ⊢[PRAAx] normSq (axisDisplacement one one one one) ≐ zero := by
    apply deriveNat
    dsimp only [axisDisplacement]
    rw [normSq_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  exact le_congr ((congrMul (.eqRefl _) norm).eqTrans (mul_zero _)).eqSymm (.eqRefl _)
    (zero_le _)

/-! ## The nonprincipal tables -/

/-- The denominator of the radius of the disk for a nonprincipal table of the level `q`, with the
guard `1/N` at the pole. -/
def scheduledRadius (q N : PTm n) : PTm n :=
  num 16*(PrimeWindowNearOneDerivativeBound.derivativeCap q*N)+two*inverseRadius q

/-- **The guard at the pole.** For every ordinal `o < count (M^e)`, with `M^e ≤ N^A` and
`guardThreshold M A ≤ N`, the scheduled Taylor value at the pole is at least `1/N` in absolute
value, at every stage `k ≥ guardStage M e o J 1`. -/
theorem scheduled_pole_guard (M A e o J k N : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (guardStage M e o J one) k) :
    Γ ⊢[PRAAx] lower
      (evaluate (tableAt (pw M e) o J k (coefficientPrecisionFor (pw M e) J k))
        (centeredVertex J one zero one zero)) one N := by
  have g := (scheduled_guard M A e o J k one one one one N hM h4 he ho (le_refl one)
    (Common.one_le_succ (num 7))
    (le_of_eq_add (d := num 31) (by ipra_ring)) (le_of_eq_add (d := num 3) (by ipra_ring))
    (le_of_eq_add (d := zero) (by ipra_ring)) level hN (pole_within N) hk).andE₁
  exact lower_congr (evaluate_congr (.eqRefl _) (pole_vertex J)) (.eqRefl _) (.eqRefl _) g

/-- **The defect of a nonprincipal table.** For every canonical `z` with `|z - c| ≤ 1/R`, where
`R ≥ scheduledRadius (M^e) N`, the scheduled table `V` of the ordinal `o` satisfies
`|1 - V(z)/V(c)| ≤ 1/2`. -/
theorem scheduled_defect (M A e o J k N R z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (guardStage M e o J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] bounded
      (qsub qone
        (qmul (evaluate (tableAt (pw M e) o J k (coefficientPrecisionFor (pw M e) J k)) z)
          (reciprocal
            (evaluate (tableAt (pw M e) o J k (coefficientPrecisionFor (pw M e) J k))
              (centeredVertex J one zero one zero))))) one two := by
  let q := pw M e
  let c := centeredVertex J one zero one zero
  let H := PrimeWindowNearOneDerivativeBound.derivativeCap q
  have hN1 : Γ ⊢[PRAAx] le one N :=
    le_trans (Common.one_le_succ _) (le_trans (maximum_right _ _) hN)
  have hq : Γ ⊢[PRAAx] le one q := pw_one_le (le_of_lt hM) e
  have hRad : Γ ⊢[PRAAx] le one (inverseRadius q) :=
    positive_product _ _ Common.one_le_two (Common.one_le_succ _)
  have hHalf : Γ ⊢[PRAAx] le (two*(inverseRadius q*one)) R :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (le_add_left (two*inverseRadius q) _)) hR
  have hR1 : Γ ⊢[PRAAx] le one R :=
    le_trans (positive_product _ _ Common.one_le_two (positive_product _ _ hRad (le_refl one)))
      hHalf
  have guard := scheduled_pole_guard M A e o J k N hM h4 he ho level hN hk
  have inc := PrimeWindowNearOneVariation.scheduled_distance q o J k c z one R hq ho hk0
    (pole_canonical J) hz
    (distance_radius_mono_same hRad (zero_le one) (distance_refl_zero c _ hRad)) hR1 near hHalf
  have pay : Γ ⊢[PRAAx] le (two*((num 8*H*one)*N)) R :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (le_add_right (num 16*(H*N)) _)) hR
  exact defect_of_increment _ _ N (num 8*H*one) R hN1 hR1 guard inc pay

/-- **The lower bound for a nonprincipal table on the disk.** Under the hypotheses of
`scheduled_defect`, `|V(z)| ≥ 1/(2·N)`. -/
theorem scheduled_lower (M A e o J k N R z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (guardStage M e o J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] lower
      (evaluate (tableAt (pw M e) o J k (coefficientPrecisionFor (pw M e) J k)) z) one
      (two*N) := by
  have hN1 : Γ ⊢[PRAAx] le one N :=
    le_trans (Common.one_le_succ _) (le_trans (maximum_right _ _) hN)
  exact lower_of_defect _ _ N hN1
    (scheduled_defect M A e o J k N R z hM h4 he ho level hN hk hk0 hz hR near)
    (inverse_bound _ one N (le_refl one) hN1
      (scheduled_pole_guard M A e o J k N hM h4 he ho level hN hk))

/-! ## The principal source -/

/-- The denominator of the radius of the disk for the principal source of the base `M`. -/
def principalRadius (M J : PTm n) : PTm n :=
  two*(PrincipalRightUniformDerivative.valueCap M J*poleDenominator M)+two

/-- **The guard at the pole.** The pole-corrected principal value at the pole is at least
`1/(8·M)` in absolute value, at every report stage. -/
theorem principal_pole_guard (M J u : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] lower
      (evaluate (source M J (reportStage M J u)) (centeredVertex J one zero one zero)) one
      (poleDenominator M) := by
  let B := poleDenominator M
  let k := reportStage M J u
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hM
  have atPole : Γ ⊢[PRAAx] centerValue M J k ≐
      evaluate (source M J k) (centeredVertex J one zero one zero) :=
    evaluate_congr (.eqRefl _) (pole_point_eq_vertex J)
  have floor : Γ ⊢[PRAAx]
      lower (evaluate (source M J k) (centeredVertex J one zero one zero)) (two+one) B :=
    lower_congr atPole (by ipra_ring) (.eqRefl _)
      (CountedDiskPrincipalPoleCollar.stored_pole_lower M J (reportLength u) hM
        (report_length_large u))
  exact lower_weaken _ one B (two+one) B hB hB
    (mul_le_mul_right B (le_of_eq_add (d := two) (by ipra_ring))) floor

/-- Every canonical point within `1/D` of the pole, `D ≥ 2`, lies in the inner disk of the chart
of the principal source. -/
theorem inner_disk (J z D : PTm n) (hz : Γ ⊢[PRAAx] canonical z) (hD : Γ ⊢[PRAAx] le two D)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one D) :
    Γ ⊢[PRAAx] bounded z (PrincipalRightUniformDerivative.innerNumerator J) (num 8) := by
  have g := exact_vertex J z D hz hD near
  have top : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left (num 8) J)
  exact bound_congr g.andE₂.andE₂.andE₂.andE₂.andE₂ (.eqRefl _) (.eqRefl _)
    (centered_vertex_three_eighths_gap J _ one _ _ g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁
      (le_congr (.eqRefl _) (by ipra_ring) g.andE₂.andE₂.andE₂.andE₁) top)

/-- **The defect of the principal source.** For every canonical `z` with `|z - c| ≤ 1/R`, where
`R ≥ principalRadius M J`, the principal source `G` satisfies `|1 - G(z)/G(c)| ≤ 1/2`. -/
theorem principal_defect (M J u R z : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] bounded
      (qsub qone
        (qmul (evaluate (source M J (reportStage M J u)) z)
          (reciprocal
            (evaluate (source M J (reportStage M J u)) (centeredVertex J one zero one zero)))))
      one two := by
  let B := poleDenominator M
  let c := centeredVertex J one zero one zero
  let k := reportStage M J u
  let W := PrincipalRightUniformDerivative.valueCap M J
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hM
  have hR2 : Γ ⊢[PRAAx] le two R := le_trans (le_add_left two _) hR
  have hR1 : Γ ⊢[PRAAx] le one R := le_trans Common.one_le_two hR2
  have zs := inner_disk J z R hz hR2 near
  have cs : Γ ⊢[PRAAx] bounded c (PrincipalRightUniformDerivative.innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
      (le_congr (.eqRefl _) (Common.mul_one_right two).eqSymm Common.one_le_two)
      (le_of_eq_add (d := num 3) (by ipra_ring)) (zero_le _) (zero_le _)
  have inc := PrincipalRightUniformDerivative.scheduled_distance M J k c z R hM cs zs
    (pole_canonical J) hz hR1 near
  have pay : Γ ⊢[PRAAx] le (two*(W*B)) R := le_trans (le_add_right _ two) hR
  exact defect_of_increment _ _ B W R hB hR1 (principal_pole_guard M J u hM) inc pay

/-- **The lower bound for the principal source on the disk.** Under the hypotheses of
`principal_defect`, `|G(z)| ≥ 1/(16·M)`. -/
theorem principal_lower (M J u R z : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] lower (evaluate (source M J (reportStage M J u)) z) one
      (two*poleDenominator M) := by
  have hB : Γ ⊢[PRAAx] le one (poleDenominator M) :=
    positive_product _ _ (Common.one_le_succ (num 7)) hM
  exact lower_of_defect _ _ (poleDenominator M) hB (principal_defect M J u R z hM hz hR near)
    (inverse_bound _ one (poleDenominator M) (le_refl one) hB (principal_pole_guard M J u hM))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelDefect
