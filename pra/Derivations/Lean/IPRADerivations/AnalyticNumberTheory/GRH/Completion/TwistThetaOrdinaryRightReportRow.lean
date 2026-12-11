import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryTableObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreValidity

/-! The native right-strip quarter floor pays the original twisted
detector on the part of the report to the right of the Mellin strip. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightReportRow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values_succ)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeRemainderTwistOrdinal (table)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditTransfer (passRow)
open TwistChoiceCount (gammaExponent)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaTableMargin (tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_clock (q X h : PTm n) :
    Γ ⊢[PRAAx] le (num 8) (binaryLength (tableErrorDen q X h)) := by
  let F := tableErrorDen q X h
  let r := binaryLength F
  let U := unit (gammaExponent h)
  have factor : Γ ⊢[PRAAx] le one (num 4*((q*X)*(q*X)+num 3)*pw two (two*q)) := by ipra_pos
  have fit : Γ ⊢[PRAAx] le U F :=
    le_congr (Common.mul_one_right U) (by dsimp only [U,F,unit,tableErrorDen]; ipra_ring) (mul_le_mul_left U factor)
  have exp : Γ ⊢[PRAAx] le (num 8) (gammaExponent h) := le_add_right _ _
  have lower : Γ ⊢[PRAAx] le (num 256) (unit r) :=
    le_trans (le_congr (pw_numeral 2 8) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp))
      (le_trans fit (binary_length_correct F).andE₁)
  ipra_rcases lt_or_le r (num 8) as early | late with [lower]
  · have early' : lt r (num 8) :: Γ ⊢[PRAAx] le r (num 7) := by ipra_le! with [early]
    have upper := le_congr (.eqRefl _) (pw_numeral 2 7) (pw_le_pw_exp Common.one_le_two early')
    have strict : lt r (num 8) :: Γ ⊢[PRAAx] lt (num 128) (num 256) := by ipra_le!
    exact le_lt_absurd _ (le_trans lower upper) strict
  · exact late

private theorem margin_room (q X h : PTm n) :
    Γ ⊢[PRAAx] le (num 16) (marginAtWidth q X h) := by
  let e := two*q+gammaExponent h+one
  let C := (q*X)*(q*X)+num 3
  have exp : Γ ⊢[PRAAx] le one e := le_add_left _ _
  have pow : Γ ⊢[PRAAx] le two (pw two e) := le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp)
  have hC : Γ ⊢[PRAAx] le two C := by ipra_le! using [C]
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (Common.mul_le_mul pow hC))

/-- At any positive base modulus the twist of every augmented ordinal
is live. Thus the same right-strip estimate works for all the columns. -/
theorem passing_at_level (q P o J ks W h S H i j r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (prime : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (cop : Γ ⊢[PRAAx] gcd q P ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le (two*S) i)
    (right : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 8) r)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ ks)) :
    Γ ⊢[PRAAx] passRow q P J ks (centeredVertex J S H i j) (marginAtWidth q W h) o := by
  let b := entry (table q P) o
  let w := centeredVertex J S H i j
  let M := marginAtWidth q W h
  have pos := Common.one_le_mul q P hq (le_trans Common.one_le_two prime.andE₁)
  have live := (twist_table_live q P o hq prime odd cop ho).andE₁
  have near := RetainedTaylorRightStripMargin.stored_lower r (q*P) b J (succ ks) S H i j
    pos live hS left right hj hH hr stage
  have room := margin_room (Γ := Γ) q W h
  have fit : Γ ⊢[PRAAx] le (num 4*num 4) (one*M) := le_congr (by ipra_ring) (one_mul M).eqSymm room
  have paid := lower_mono _ one (num 4) (num 4) M (by ipra_le!) (le_trans (by ipra_le!) room) fit near
  exact lower_congr (values_succ (q*P) J (succ ks) w b live) (.eqRefl _) (.eqRefl _) paid

/-- The original modulus-one report row passes at every right-strip
vertex at the same finite table stage used on the interior. -/
theorem passing_right_row (d o J ks X h S H i j : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le (two*S) i)
    (right : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (binaryLength (tableErrorDen one X h))) (succ ks)) :
    Γ ⊢[PRAAx] passRow one (succ d) J ks (centeredVertex J S H i j) (marginAtWidth one X h) o :=
  passing_at_level one (succ d) o J ks X h S H i j _ (le_refl _) prime odd
    (PowerResidue.gcd_one_left _) ho hS left right hj hH (right_clock one X h) stage

#print axioms passing_at_level
#print axioms passing_right_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightReportRow
