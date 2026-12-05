import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedMobiusRightStripLower
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFractionalVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples

/-! A uniform positive lower bound for the stored Taylor values on the
closed part of the report grid with real coordinate at least 3/2. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusStoredFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianCoefficientNameBounds (unit)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RetainedMobiusCutoffInverse (precision rootClock pays_floor)
open GaussianDyadicHyperbolaTail (threshold)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedVertexNormSamples (values values_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem strict (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le (num 3*b) (two*a)) :
    Γ ⊢[PRAAx] lt b a := by
  apply Order.lt_of_mul_lt_mul_left (c := two)
  apply lt_of_lt_of_le _ h
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (two*b) hb)

/-- The original stored slot is at least 1/576, with all cutoffs and
clock requirements for the independent Möbius head discharged. -/
theorem stored_lower (q o J k a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (h32 : Γ ⊢[PRAAx] le (num 3*b) (two*a))
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 12)) k) :
    Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J b H a j)) (succ o)) one (num 576) := by
  let s := (num 12 : PTm n)
  let Z := stage (tailIndex s zero b) zero b
  let X := Z+threshold two two two
  let g := observationClock s zero b
  let p := g+(precision X+num 7)
  let c := characterClock g+phasePrecisionFloor p
  let K := rootClock X g p a b j (b*H) b
  have hab := strict a b hb h32
  have h552 : Γ ⊢[PRAAx] le (num 552) c := le_trans (le_add_right _ _) (le_add_right _ _)
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) (le_add_left _ _)
  have pre := RetainedMobiusRightStripLower.finite_head_three_halves q o c X g p a b j (b*H) b
    hq ho (le_of_lt hab) h32 hb hb (le_add_left _ _) (le_add_left _ _) h552
    (le_trans (le_add_right _ _) (le_add_left _ _)) h7
  have cost : Γ ⊢[PRAAx] le (num 8*num 288) (unit s) :=
    le_congr (.eqRefl _) (pw_numeral 2 12).eqSymm (le_of_eq_add (d := num 1792) (by ipra_ring))
  have floor := RetainedFractionalVertexAgreement.stored_lower_from_prefix s X q o J k a b H j c K p
    (num 288) hq ho hb hab hr hj hH (.andI hq (.andI ho (.andI h552 (.andI h7 hb))))
    (le_add_right _ _) (le_add_right _ _) (pays_floor _ _ _ _ _ _ _ _) (le_add_right _ _) hk
    (Common.one_le_succ (num 287)) cost pre
  exact lower_congr ((RetainedTaylorEvaluationName.scheduled_at q o J k _).eqTrans
    (values_succ q J k _ o ho).eqSymm) (.eqRefl _) (by ipra_ring) floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusStoredFloor
