import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalColumn

/-! Replace the denominator-dependent report stage for the principal
Euler product by a fixed observation on the entire rectangle. A temporary
later report may still depend on the vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalStage

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightPrincipalValue (report_against_raw_product_strip)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianDyadicRowTail (cutoff)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (evaluate qmul ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderPrincipalLogDerivative (reportStage report_stage_late)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightUniformDerivative (innerNumerator)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap three_le_eight_anchor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (later_observation observationStage queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterDyadicRate (gap)
open RawCharacterWeightedPhaseAgreement (ordinate coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (q J s : PTm n) : PTm n := observationStage q J (succ s) one (num 5)

private theorem report_radius (J z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8)) :
    Γ ⊢[PRAAx] bounded z (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) := by
  have ei := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  have ep : Γ ⊢[PRAAx] num 128*anchor J ≐ two+RetainedTaylorDegreeBudget.innerNumerator J :=
    (congrMul (pw_numeral 2 7).eqSymm (.eqRefl _)).eqTrans
      ((RetainedTaylorDegreeBudget.radius_numerators J).andE₂.andE₂.eqTrans
        (by dsimp only [RetainedTaylorDegreeBudget.outerNumerator]; ipra_ring))
  have ep' := natEq ep
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 7)) (Common.one_le_succ (num 127))
    (by dsimp only [innerNumerator]; ipra_le 368 with 128 * ei - 8 * ep') hz

theorem compare (q J s a b j k l : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*one)))
    (hk : Γ ⊢[PRAAx] le (stage q J s) k) (hl : Γ ⊢[PRAAx] le (stage q J s) l) :
    let z := centeredVertex J b one a j
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z) (evaluate (source q J l) z)
      two (unit (succ s)) := by
  intro z
  have phase := vertex_ordinate_bound b one j hb hj
  have coord : Γ ⊢[PRAAx] bounded (coordinate a b j (b*one) b) (num 5) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (bounded_sum_one
        (bounded_radius_mono _ _ _ (num 4) one hb (le_refl _)
          (by ipra_le! with [h4]) (radius_bounded a b hb))
        (bound_congr (GaussianDeterminantSignTransport.negative_involution (ordinate j (b*one) b)
          (ofGaussian_canonical _ b hb)) (.eqRefl _) (.eqRefl _)
          (bounded_negative _ _ _ (le_refl one) phase)))
  have xy := query_eq_vertex J b one a j hb
  have hbox := bound_congr xy.eqSymm (.eqRefl _) (.eqRefl _) (report_radius J z
    (centered_vertex_three_eighths_gap J b one a j hb (by ipra_le! with [ha]) h4
      (by ipra_le! with [hj]) (by ipra_le!)))
  have ab : Γ ⊢[PRAAx] le b (num 32*a) := by ipra_le! with [ha]
  have hU := unit_positive (Γ := Γ) (succ s)
  have model (r : PTm n) := evaluate_congr (scheduled_table_at (Γ := Γ) q J r) xy
  have atStage := later_observation (Γ := Γ) q J (succ s) one (num 5) a b j (b*one) b
  exact distance_congr (model k) (model l) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU
      (atStage k hq hb hb ab phase coord hbox hk)
      (distance_symmetric _ _ _ _ hU (atStage l hq hb hb ab phase coord hbox hl)))

theorem value (s q J k steps K p b a j t C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*one)))
    (hP : Γ ⊢[PRAAx] le (num 7) p) (hg : Γ ⊢[PRAAx] gap one a b)
    (hC : Γ ⊢[PRAAx] bounded
      (qsub (centeredVertex J b one a j) (centeredVertex J one zero one zero)) C one)
    (hk : Γ ⊢[PRAAx] le (stage q J s) k)
    (hshell : Γ ⊢[PRAAx] le (tailCost C one*unit (succ s)) (unit t))
    (hN : Γ ⊢[PRAAx] le (cutoff one t)
      (length q J (witnessLength (succ s) q J a j (b*one)) steps))
    (hp : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength (succ s) q J a j (b*one)) steps a b j (b*one) b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength (succ s) q J a j (b*one)) p b) K) :
    let z := centeredVertex J b one a j
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z)
      (qmul (qsub z (centeredVertex J one zero one zero))
        (rawHead (cutoff one t) q K p a b j (b*one) b)) (num 4) (unit s) := by
  intro z
  let u := stage q J s + queryStage q J (succ s) a j (b*one)
  have old := report_against_raw_product_strip (succ s) q J u steps K p b one a j one t C
    hq hb ha h4 hj (by ipra_le!) hP (le_refl _) hg hC (le_add_left _ _) hshell hN hp hK
  have move := compare q J s a b j k (reportStage q J u) hq hb ha h4 hj hk
    (le_trans (le_add_right _ _) (report_stage_late q J u hq))
  have hu := unit_positive (Γ := Γ) (succ s)
  exact distance_radius_mono _ _ (two+num 4) (unit (succ s)) (num 4) (unit s) hu (unit_positive s)
    (by dsimp only [unit]; ipra_rw [pw_succ two s]; ipra_le!)
    (distance_triangle_same _ _ _ _ _ _ hu move old)

#print axioms compare
#print axioms value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalStage
