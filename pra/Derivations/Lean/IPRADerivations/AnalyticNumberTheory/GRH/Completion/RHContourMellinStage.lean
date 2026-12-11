import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightNames

/-! Compare the late names read by the fixed Mellin grid with an
independently chosen stage of the contour's Taylor tables. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GeneratedExponentTables (count)
open MellinTwistColumns (modelData)
open MellinTwistModel (twist_at twistBody twistedCharacterSum)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerCharactersSum (characterSum logDerivative quotientBody quotientData quotient_body_at)
open QuadraticRightBoxGrid (centeredVertex)
open StageOneOverlapClassSum (log_derivative_read)
open StageOneOverlapLogDerivative (logarithmic_derivative_against_progression progressionPrecision taylorStage)
open WideRightNames (charName characterNames nameModelData ownNameBody own_name_at twistNameBody twist_name_at twistedNames)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem name_against_table (r q o J k s a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (high : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (stage : Γ ⊢[PRAAx] le (taylorStage r q J b) k) (later : Γ ⊢[PRAAx] le (progressionPrecision r b) s) :
    Γ ⊢[PRAAx] distanceBounded (charName q o s a b j (b*H))
      (logDerivative q o J k (centeredVertex J b H a j)) one (unit r) :=
  distance_symmetric _ _ _ _ (unit_positive r)
    (distance_congr (log_derivative_read q o J k a b H j).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (logarithmic_derivative_against_progression r q o J k s a b H j hq ho hb ha high hj hH stage later))

theorem sum_names_of_rows (r q d J k s a b H j : PTm n) :
    let z := centeredVertex J b H a j
    (∀ o : PTm n, lt o (count q) :: Γ ⊢[PRAAx]
      distanceBounded (charName q o s a b j (b*H)) (logDerivative q o J k z) one (unit r)) →
    (∀ o : PTm n, lt o (succ (count q)) :: Γ ⊢[PRAAx]
      distanceBounded (charName (q*d) (entry (table q d) o) s a b j (b*H))
        (logDerivative (q*d) (entry (table q d) o) J k z) one (unit r)) →
    (Γ ⊢[PRAAx] distanceBounded (characterNames q d s a b j (b*H))
        (characterSum q J k z) (count q*one) (unit r) ⋏
      distanceBounded (twistedNames q d s a b j (b*H))
        (twistedCharacterSum q d J k z) (succ (count q)*one) (unit r)) := by
  intro z own twisted
  let x := nameModelData q d s a b j (b*H)
  let y := quotientData q J k z
  let w := modelData q d J k z
  let U := unit r
  have hU := unit_positive (Γ := Γ) r
  refine .andI (sum_distance_of_counterexample ownNameBody quotientBody (count q) x y one U hU ?_)
    (sum_distance_of_counterexample twistNameBody twistBody (succ (count q)) x w one U hU ?_)
  · let o := counterexample ownNameBody quotientBody (count q) x y one U
    exact distance_congr (own_name_at o q d s a b j (b*H)).eqSymm
      (quotient_body_at o q J k z).eqSymm (.eqRefl _) (.eqRefl _)
      (own o)
  · let o := counterexample twistNameBody twistBody (succ (count q)) x w one U
    exact distance_congr (twist_name_at o q d s a b j (b*H)).eqSymm
      (twist_at o q d J k z).eqSymm (.eqRefl _) (.eqRefl _)
      (twisted o)

/-- Both name sums use the late grid clock s. The error is controlled
by a separate precision r for the earlier Taylor stage k. -/
theorem names_against_tables (r q d J k s a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (high : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (own : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (twisted : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k)
    (later : Γ ⊢[PRAAx] le (progressionPrecision r b) s) :
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (characterNames q d s a b j (b*H))
        (characterSum q J k z) (count q*one) (unit r) ⋏
      distanceBounded (twistedNames q d s a b j (b*H))
        (twistedCharacterSum q d J k z) (succ (count q)*one) (unit r) := by
  intro z
  have hqd := Common.one_le_mul _ _ hq (le_trans Common.one_le_two hd.andE₁)
  exact sum_names_of_rows r q d J k s a b H j
    (fun o => name_against_table r q o J k s a b H j hq.wk Prf.hyp0 hb.wk ha.wk high.wk hj.wk hH.wk own.wk later.wk)
    (fun o =>
      let e := entry (table q d) o
      let live := (twist_table_live q d o hq.wk hd.wk odd.wk cop.wk Prf.hyp0).andE₁
      (name_against_table r (q*d) e J k s a b H j hqd.wk live hb.wk ha.wk high.wk hj.wk hH.wk
        twisted.wk later.wk))

#print axioms name_against_table
#print axioms names_against_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinStage
