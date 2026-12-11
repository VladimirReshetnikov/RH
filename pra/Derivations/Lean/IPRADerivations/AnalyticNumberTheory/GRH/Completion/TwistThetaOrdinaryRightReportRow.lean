import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryTableObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreValidity

/-! The native right-strip quarter floor pays the original modulus-one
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
open GeneratedExponentTables (count indexOfRaw)
open GeneratedVertexNormSamples (values_succ)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live)
open PrimeRemainderPrincipalTwistOrdinal (ordinary_twist_index)
open PrimeRemainderTwistOrdinal (table)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (scheduled scheduled_at subst_scheduled)
open TwistAuditTransfer (passRow)
open TwistChoiceCount (gammaExponent)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaTableMargin (tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_clock (X h : PTm n) :
    Γ ⊢[PRAAx] le (num 8) (binaryLength (tableErrorDen one X h)) := by
  let F := tableErrorDen one X h
  let r := binaryLength F
  let U := unit (gammaExponent h)
  have factor : Γ ⊢[PRAAx] le one (num 4*((one*X)*(one*X)+num 3)*pw two (two*one)) := by ipra_pos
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

private theorem margin_room (X h : PTm n) :
    Γ ⊢[PRAAx] le (num 16) (marginAtWidth one X h) := by
  let e := two*one+gammaExponent h+one
  let C := (one*X)*(one*X)+num 3
  have exp : Γ ⊢[PRAAx] le one e := le_add_left _ _
  have pow : Γ ⊢[PRAAx] le two (pw two e) := le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp)
  have hC : Γ ⊢[PRAAx] le two C := by ipra_le! using [C]
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (Common.mul_le_mul pow hC))

/-- The original modulus-one report row passes at every right-strip
vertex at the same finite table stage used on the interior. -/
theorem passing_right_row (d o J ks X h S H i j : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le (two*S) i)
    (right : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (binaryLength (tableErrorDen one X h))) (succ ks)) :
    Γ ⊢[PRAAx] passRow one (succ d) J ks (centeredVertex J S H i j) (marginAtWidth one X h) o := by
  let b := indexOfRaw (succ d) (legendreRaw (succ d))
  let w := centeredVertex J S H i j
  let r := binaryLength (tableErrorDen one X h)
  let value := RetainedTaylorRightStripMargin.value (succ d) b J (succ ks) S H i j
  let M := marginAtWidth one X h
  have hq := Common.one_le_succ (Γ := Γ) d
  have live := (legendre_index_live (succ d) prime odd).andE₁
  have near := RetainedTaylorRightStripMargin.stored_lower r (succ d) b J (succ ks) S H i j hq live hS
    left right hj hH (right_clock X h) stage
  have floor := margin_room (Γ := Γ) X h
  have fit : Γ ⊢[PRAAx] le (num 4*num 4) (one*M) :=
    le_congr (by ipra_ring) (one_mul M).eqSymm floor
  have hM : Γ ⊢[PRAAx] le one M := le_trans (by ipra_le!) floor
  have strengthened := lower_mono value one (num 4) (num 4) M (by ipra_le!) hM fit near
  have e := ordinary_twist_index (succ d) o prime odd ho
  have read : Γ ⊢[PRAAx] scheduled (one*succ d) (entry (table one (succ d)) o) J (succ ks) w ≐
      scheduled (succ d) b J (succ ks) w := by
    ipra_congr (scheduled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [one_mul (succ d),e,.eqRefl J,.eqRefl (succ ks),.eqRefl w] using [subst_scheduled]
  have exactTable := (scheduled_at (Γ := Γ) (one*succ d) (entry (table one (succ d)) o) J (succ ks) w).eqSymm.eqTrans read
  have original := (values_succ (succ d) J (succ ks) w b live).eqTrans (scheduled_at (succ d) b J (succ ks) w)
  exact lower_congr (original.eqTrans exactTable.eqSymm) (.eqRefl _) (.eqRefl _) strengthened

#print axioms passing_right_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightReportRow
