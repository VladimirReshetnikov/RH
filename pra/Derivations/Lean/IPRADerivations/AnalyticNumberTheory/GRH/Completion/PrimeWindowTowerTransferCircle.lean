import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferFunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadSchedule

/-!
# The function of Newman's method on the circle against the tail of the class sum at a vertex

Notation. The schedule of `PrimeWindowTowerScheduleClassSum` at the base `M`, the level `e`, the
chart `J`, the height `H`, the disk denominator `N`, the gap `g` and the accuracy `ρ` has the mesh
`1/b`, `b = 2^β`, the precision `p`, the stage `k = tableStage M e J N g ρ` of the nonprincipal
tables and the stage `reportStage M J u`, `u = principalStage M e J H N g ρ`, of the principal
table. The pole is `c = centeredVertex J one zero one zero`. The head table is

    Hd = headTable (M^e) p (headMesh p B) (headDegree p B) c m,

the table of `PrimeWindowTowerHeadTable` with the level `M^e`, the clock `p` of the weights, the
mesh `headMesh p B = meshPrecisionAtRadius p B 1` of the logarithms, the degree
`headDegree p B = 5·(p + B·(outer 1 - 1))` and `m ≤ 2^B` rows.

* `head_degree_pays`: the degree satisfies the inequality of
  `PrimeWindowTowerHeadSchedule.scheduled_head_agreement`.
* `transfer_at_vertex`: let `z` be canonical with `|z - c| ≤ 1/(2·R)`,
  `R ≥ scheduledRadius (M^e) N + principalRadius M J`, and let `z' = centeredVertex J b H a j` be a
  vertex with `|z' - z| ≤ S/E`, `2·(2·R)·S ≤ E`, that satisfies the guards of
  `PrimeWindowTowerScheduleClassSum.newman_function_within` and lies within `1/R` of the pole.
  If `m ≤ X` for the cutoff `X` of the class sum and five payments hold for a common accuracy
  `1/Q`, then

      |newmanFunction(z) + (z - c)·Hd(z) - (z' - c)·classTail(z')| ≤ 6/Q,

  where `classTail` is the sum of the summands of the scheduled class sum at the vertex with the
  indices `m ≤ i < X` (`PrimeWindowTowerTransferSplit.classTail`).
* `transfer_on_circle`: the same for `z = circlePoint J X w`, `|w| = 1`, and the rounded vertex
  `z' = roundedVertex J X b H w` of `PrimeWindowTowerTransferRounding`, with `S/E = 2/b`. The
  hypotheses on the vertex are replaced by

      2·R ≤ X,   8·R ≤ b,   1 ≤ H ≤ 8,   deepRight X g w   (`Re w ≥ X/g`).

The five payments, with `D = diskCap M e J N`, `C = m·rowCap (M^e) B`:

    D·Q ≤ 2^(K+1),   8·(2·R)·(1 + 2·D)·S·Q ≤ E,   5·Q ≤ 2^ρ,   17·C·S·Q ≤ E,
    m·rowError (M^e) B·Q ≤ 2^p.

The remaining hypotheses are the guards `2 ≤ M`, `4 ∣ M`, `2 ≤ e`, `M^e ≤ N^A`,
`towerThreshold M A J ≤ N`, `1 ≤ g`. The module does not bound the tail.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferCircle

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd
  qadd_canonical qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bounded_negative qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open PrimeWindowTowerContourFunction (circlePoint circle_point_near)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerHeadAgreement (rowError)
open PrimeWindowTowerHeadBound (rowCap)
open PrimeWindowTowerHeadSchedule (scheduled_head_agreement)
open PrimeWindowTowerHeadTable (headTable head_table_evaluation)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerPrincipalColumn (outsideAxis)
open PrimeWindowTowerScheduleClassSum (beta cutoffX newman_function_within precision
  principalStage tableStage towerThreshold)
open PrimeWindowTowerTransferFunction (cancel_head head_product_transfer
  newman_function_transfer)
open PrimeWindowTowerTransferRounding (imagIndex realIndex roundedVertex rounded_vertex_near)
open PrimeWindowTowerTransferSplit (classHead classTail class_sum_split)
open PrimeWindowTowerTransferStage (disk_le_scheduled_radius table_stage_clock
  table_stage_uniform)
open PrimeWindowTowerTransferVertex (deepRight imag_index_lt real_index_gt real_index_le
  rounded_vertex_gap rounded_vertex_outside rounded_vertex_within)
open PrincipalWeightedRowBudget (outer)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius)
open RawCharacterDyadicRate (gap)
open RetainedAxisGridDistance (distance_to_axis withinAxis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mesh of the rational logarithms of the head table. -/
def headMesh (p B : PTm n) : PTm n := meshPrecisionAtRadius p B one

/-- The degree of the head table. -/
def headDegree (p B : PTm n) : PTm n := num 5*(p+B*monus (outer one) one)

/-- **The degree of the head table pays the degree inequality.** -/
theorem head_degree_pays (p B : PTm n) :
    Γ ⊢[PRAAx] le (p+B*monus (outer one) one) (two*quo (succ (headDegree p B)) (num 5)) :=
  le_trans (Division.le_quo_of_mul_le (c := num 4) (.eqRefl _) (le_succ_self _))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))

private theorem radius_pos (M e J N R : PTm n)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R) :
    Γ ⊢[PRAAx] le one R :=
  le_trans Common.one_le_two
    (le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hR))

private theorem disk_pos (M A J N : PTm n) (hM : Γ ⊢[PRAAx] le two M)
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N) : Γ ⊢[PRAAx] le one N :=
  le_trans (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7))
      (le_trans Common.one_le_two hM)) (Common.one_le_succ _))
    (le_trans (le_trans (le_add_left _ (guardThreshold M A)) (le_add_right _ _)) large)

/-- **The function of Newman's method near a vertex against the tail of the class sum.** -/
theorem transfer_at_vertex (M A e J H N g ρ a j G R K z B m S E Q : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hg : Γ ⊢[PRAAx] le one g) (hH : Γ ⊢[PRAAx] le H (num 8))
    (ha : Γ ⊢[PRAAx] lt (unit (beta M e J N g ρ)) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*unit (beta M e J N g ρ)))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit (beta M e J N g ρ)*H)))
    (hgap : Γ ⊢[PRAAx] gap g a (unit (beta M e J N g ρ)))
    (near : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N g ρ)) H a j N)
    (hG : Γ ⊢[PRAAx] le one G)
    (apart : Γ ⊢[PRAAx] outsideAxis (unit (beta M e J N g ρ)) H a j G)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (nearR : Γ ⊢[PRAAx] withinAxis (unit (beta M e J N g ρ)) H a j R)
    (hz : Γ ⊢[PRAAx] canonical z)
    (nearz : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (two*R))
    (hE : Γ ⊢[PRAAx] le one E) (hQ : Γ ⊢[PRAAx] le one Q)
    (hstep : Γ ⊢[PRAAx]
      distanceBounded (centeredVertex J (unit (beta M e J N g ρ)) H a j) z S E)
    (hhalf : Γ ⊢[PRAAx] le (two*((two*R)*S)) E)
    (hmB : Γ ⊢[PRAAx] le m (unit B))
    (hmX : Γ ⊢[PRAAx] le m (cutoffX M e J N g ρ))
    (pay₁ : Γ ⊢[PRAAx] le (diskCap M e J N*Q) (unit (succ K)))
    (pay₂ : Γ ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap M e J N+(one+diskCap M e J N)))*S)*Q) E)
    (pay₃ : Γ ⊢[PRAAx] le (num 5*Q) (unit ρ))
    (pay₄ : Γ ⊢[PRAAx]
      le ((S*(m*rowCap (pw M e) B)+one*(num 8*((two*one)*(m*rowCap (pw M e) B))*S))*Q) E)
    (pay₅ : Γ ⊢[PRAAx]
      le ((m*rowError (pw M e) B)*Q) (unit (precision M e J H N g ρ))) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd
        (newmanFunction M e J (tableStage M e J N g ρ)
          (reportStage M J (principalStage M e J H N g ρ)) z)
        (qmul (qsub z (centeredVertex J one zero one zero))
          (evaluate
            (headTable (pw M e) (precision M e J H N g ρ)
              (headMesh (precision M e J H N g ρ) B) (headDegree (precision M e J H N g ρ) B)
              (centeredVertex J one zero one zero) m) z)))
      (qmul
        (qsub (centeredVertex J (unit (beta M e J N g ρ)) H a j)
          (centeredVertex J one zero one zero))
        (classTail M e J H N g ρ a j m))
      (num 6) Q :=
  let b := unit (beta M e J N g ρ)
  let p := precision M e J H N g ρ
  let c := centeredVertex J one zero one zero
  let z' := centeredVertex J b H a j
  let k := tableStage M e J N g ρ
  let u := principalStage M e J H N g ρ
  let Hd := headTable (pw M e) p (headMesh p B) (headDegree p B) c m
  let Hh := classHead M e J H N g ρ a j m
  let Tl := classTail M e J H N g ρ a j m
  have hb1 : Γ ⊢[PRAAx] le one b := unit_positive _
  have hP : Γ ⊢[PRAAx] le one (unit p) := unit_positive _
  have hR1 : Γ ⊢[PRAAx] le one R := radius_pos M e J N R hR
  have hz' : Γ ⊢[PRAAx] canonical z' :=
    canonical_pair _ _ (normalize_well_formed _ _ hb1) (normalize_well_formed _ _ hb1)
  have near' : Γ ⊢[PRAAx] distanceBounded z' c one R := distance_to_axis J b H a j R hb1 hR1 nearR
  have nearOne' : Γ ⊢[PRAAx] distanceBounded z' c one one :=
    distance_radius_mono_den (le_refl one) hR1 near'
  -- the function at `z` against the class sum at the vertex
  have function := distance_triangle_same _ _ _ _ _ _ hQ
    (newman_function_transfer M A e J k u N R K z z' S E Q hM h4 he level
      (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) large)
      (table_stage_uniform M e J N g ρ) (table_stage_clock M e J N g ρ) hz hz' hR nearz near' hE hQ
      hstep hhalf pay₁ pay₂)
    (distance_radius_mono _ _ _ (unit ρ) one Q (unit_positive _) hQ (by ipra_le sl pay₃)
      (newman_function_within M A e J H N g ρ a j G hM h4 he level large hg hH ha h3 hj hgap near
        hG apart))
  -- the head table at `z` against the head of the class sum at the vertex
  have head := distance_triangle_same _ _ _ _ _ _ hQ
    (distance_radius_mono _ _ _ E one Q hE hQ (by ipra_le sl pay₄)
      (head_product_transfer (pw M e) p (headMesh p B) (headDegree p B) c z z' B m S E hmB hz hz'
        (distance_radius_mono_den (positive_product _ _ Common.one_le_two (le_refl one))
          (mul_le_mul_left two hR1) nearz)
        nearOne' hE hstep (by ipra_le 4 * sl hR1 * 𝔞 S + sl hhalf)))
    (distance_radius_mono _ _ _ (unit p) one Q hP hQ (by ipra_le sl pay₅)
      (distance_mul_left_one hP nearOne' (distance_symmetric _ _ _ _ hP
        (distance_congr (.eqRefl _)
          (head_table_evaluation (pw M e) p (headMesh p B) (headDegree p B) c m z').eqSymm (.eqRefl _)
          (.eqRefl _)
          (distance_mul_left_one hP (bounded_negative _ one one (le_refl one) qone_bounded)
            (scheduled_head_agreement M e J H N g ρ a j (headMesh p B) (headDegree p B) B
              m (disk_pos M A J N hM large) near (le_refl _) hmB (head_degree_pays p B)))))))
  -- the sum
  distance_congr (.eqRefl _)
    ((qadd_congr (qmul_congr (.eqRefl _) (class_sum_split M e J H N g ρ a j m hmX)) (.eqRefl _)).eqTrans
      (cancel_head (qsub z' c) Hh Tl))
    (by ipra_ring) (.eqRefl _) (sum_distance _ _ _ _ _ _ Q hQ function head)

/-- **The function of Newman's method on the circle against the tail of the class sum at the
rounded vertex.** -/
theorem transfer_on_circle (M A e J H N g ρ R K X w B m Q : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A J) N)
    (hg : Γ ⊢[PRAAx] le one g)
    (hH1 : Γ ⊢[PRAAx] le one H) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (hX : Γ ⊢[PRAAx] le (two*R) X)
    (hb : Γ ⊢[PRAAx] le (num 8*R) (unit (beta M e J N g ρ)))
    (hu : Γ ⊢[PRAAx] unitCircle w)
    (deep : Γ ⊢[PRAAx] deepRight X g w)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hmB : Γ ⊢[PRAAx] le m (unit B))
    (hmX : Γ ⊢[PRAAx] le m (cutoffX M e J N g ρ))
    (pay₁ : Γ ⊢[PRAAx] le (diskCap M e J N*Q) (unit (succ K)))
    (pay₂ : Γ ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap M e J N+(one+diskCap M e J N)))*two)*Q)
        (unit (beta M e J N g ρ)))
    (pay₃ : Γ ⊢[PRAAx] le (num 5*Q) (unit ρ))
    (pay₄ : Γ ⊢[PRAAx]
      le ((two*(m*rowCap (pw M e) B)+one*(num 8*((two*one)*(m*rowCap (pw M e) B))*two))*Q)
        (unit (beta M e J N g ρ)))
    (pay₅ : Γ ⊢[PRAAx]
      le ((m*rowError (pw M e) B)*Q) (unit (precision M e J H N g ρ))) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd
        (newmanFunction M e J (tableStage M e J N g ρ)
          (reportStage M J (principalStage M e J H N g ρ)) (circlePoint J X w))
        (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
          (evaluate
            (headTable (pw M e) (precision M e J H N g ρ)
              (headMesh (precision M e J H N g ρ) B) (headDegree (precision M e J H N g ρ) B)
              (centeredVertex J one zero one zero) m) (circlePoint J X w))))
      (qmul
        (qsub (roundedVertex J X (unit (beta M e J N g ρ)) H w)
          (centeredVertex J one zero one zero))
        (classTail M e J H N g ρ (realIndex X (unit (beta M e J N g ρ)) w)
          (imagIndex X (unit (beta M e J N g ρ)) H w) m))
      (num 6) Q :=
  let b := unit (beta M e J N g ρ)
  have hb1 : Γ ⊢[PRAAx] le one b := unit_positive _
  have hR1 : Γ ⊢[PRAAx] le one R := radius_pos M e J N R hR
  have hNR : Γ ⊢[PRAAx] le N R :=
    le_trans (disk_le_scheduled_radius (pw M e) N) (le_trans (le_add_right _ _) hR)
  have hX1 : Γ ⊢[PRAAx] le one X := by ipra_le 2 * sl hR1 + 1 + sl hX
  transfer_at_vertex M A e J H N g ρ (realIndex X b w) (imagIndex X b H w) g R K
    (circlePoint J X w) B m two b Q hM h4 he level large hg hH
    (real_index_gt X g b w hX1 hg deep) (real_index_le X b w hX1 hb1 hu)
    (imag_index_lt X b H w (by ipra_le 2 * sl hR1 + sl hX) hb1 hH1 hu)
    (rounded_vertex_gap X g b w hX1 hg deep)
    (rounded_vertex_within J X b H N w (disk_pos M A J N hM large) (by ipra_le 2 * sl hNR + sl hX)
      (by ipra_le 4 * sl hNR + 4 * 𝔞 R + sl hb) hH1 hu)
    hg (rounded_vertex_outside X g b H w hX1 hg deep) hR
    (rounded_vertex_within J X b H R w hR1 hX (by ipra_le 4 * 𝔞 R + sl hb) hH1 hu)
    (qadd_canonical _ _)
    (distance_radius_mono_den (positive_product _ _ Common.one_le_two hR1) hX
      (circle_point_near J X w hX1 hu))
    hb1 hQ (rounded_vertex_near J X b H w hX1 hb1 hH1 hu)
    (by ipra_le sl hb) hmB hmX pay₁ pay₂ pay₃ pay₄ pay₅

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferCircle
