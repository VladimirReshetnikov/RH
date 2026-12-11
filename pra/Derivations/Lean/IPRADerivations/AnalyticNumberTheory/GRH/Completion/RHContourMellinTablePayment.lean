import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinStageStability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightAtomBound

/-! Transfer the determinant comparison at the finite Mellin grid to
its native Taylor tables with a precision cost independent of the grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinTablePayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinBridgePower (atomFactor mellinPoint)
open MellinTwistModel (twistedCharacterSum)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersSum (characterSum)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourMellinStage (sum_names_of_rows)
open RHContourMellinStageStability (name_against_stable_table stage)
open RHContourRightAtomBound (atom_unit_bound)
open StageOneOverlapLogDerivative (progressionPrecision)
open WideRightNames (characterNames twistedNames)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem names_against_stable_tables (r q d J k s a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (left : Γ ⊢[PRAAx] le (two*b) a)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (own : Γ ⊢[PRAAx] le (stage (succ r) q J) k)
    (twisted : Γ ⊢[PRAAx] le (stage (succ r) (q*d) J) k)
    (later : Γ ⊢[PRAAx] le (progressionPrecision (succ r) b) s) :
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (characterNames q d s a b j (b*H))
        (characterSum q J k z) (count q*one) (unit r) ⋏
      distanceBounded (twistedNames q d s a b j (b*H))
        (twistedCharacterSum q d J k z) (succ (count q)*one) (unit r) := by
  intro z
  have hqd := Common.one_le_mul _ _ hq (le_trans Common.one_le_two hd.andE₁)
  exact sum_names_of_rows r q d J k s a b H j
    (fun o => name_against_stable_table r q o J k s a b H j hq.wk Prf.hyp0 hb.wk left.wk
      right.wk hj.wk hH.wk own.wk later.wk)
    (fun o =>
      let e := entry (table q d) o
      let live := (twist_table_live q d o hq.wk hd.wk odd.wk cop.wk Prf.hyp0).andE₁
      name_against_stable_table r (q*d) e J k s a b H j hqd.wk live hb.wk left.wk
        right.wk hj.wk hH.wk twisted.wk later.wk)

def comparisonBits (q m : PTm n) := succ m+binaryLength (count q+succ (count q))

theorem determinant_against_tables (m q d J k s a b H j P Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (left : Γ ⊢[PRAAx] le (two*b) a)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let r := comparisonBits q m
    let z := centeredVertex J b H a j
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let f := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
    (Γ ⊢[PRAAx] le (stage (succ r) q J) k) →
    (Γ ⊢[PRAAx] le (stage (succ r) (q*d) J) k) →
    (Γ ⊢[PRAAx] le (progressionPrecision (succ r) b) s) →
    (Γ ⊢[PRAAx] distanceBounded (qmul f Q)
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) P) (twistedNames q d s a b j (b*H))))
      one (unit (succ m))) →
    (Γ ⊢[PRAAx] distanceBounded (qmul f Q)
      (qmul I (qsub (qadd (characterSum q J k z) P) (twistedCharacterSum q d J k z))) one (unit m)) := by
  intro r z I f own twisted later fromGrid
  let C := count q
  let V := unit r
  let U := unit (succ m)
  let aName := characterNames q d s a b j (b*H)
  let bName := twistedNames q d s a b j (b*H)
  let aTable := characterSum q J k z
  let bTable := twistedCharacterSum q d J k z
  have hU := unit_positive (Γ := Γ) (succ m)
  have hV := unit_positive (Γ := Γ) r
  have rows := names_against_stable_tables r q d J k s a b H j hq hd odd cop hb left right hj hH
    own twisted later
  have unchanged : Γ ⊢[PRAAx] qsub aName aTable ≐ qsub (qadd aName P) (qadd aTable P) := by
    ipra_gauss_eq
  have aNear : Γ ⊢[PRAAx] distanceBounded (qadd aName P) (qadd aTable P) (C*one) V :=
    bound_congr unchanged (.eqRefl _) (.eqRefl _) rows.andE₁
  have sumNear := multiply_distance_bound I _ _ _ V hV (atom_unit_bound J a b j H hb left)
    (distance_difference_same _ _ _ _ _ _ _ hV aNear rows.andE₂)
  have expansion : Γ ⊢[PRAAx] V ≐ U*unit (binaryLength (C+succ C)) := pw_add two (succ m) _
  have price : Γ ⊢[PRAAx] le ((C*one+succ C*one)*U) (one*V) :=
    le_congr (by ipra_ring) ((one_mul V).eqTrans expansion).eqSymm
      (mul_le_mul_left U (binary_length_correct (C+succ C)).andE₁)
  have half := distance_radius_mono _ _ _ _ one U hV hU price sumNear
  have double : Γ ⊢[PRAAx] U ≐ unit m*two := pw_succ two m
  have payment : Γ ⊢[PRAAx] le ((one+one)*unit m) (one*U) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] unit m*two ≐ (one+one)*unit m)
      (double.eqSymm.eqTrans (one_mul _).eqSymm) (le_refl _)
  exact distance_radius_mono _ _ _ _ one (unit m) hU (unit_positive _) payment
    (distance_triangle_same _ _ _ _ _ _ hU fromGrid half)

#print axioms names_against_stable_tables
#print axioms determinant_against_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinTablePayment
