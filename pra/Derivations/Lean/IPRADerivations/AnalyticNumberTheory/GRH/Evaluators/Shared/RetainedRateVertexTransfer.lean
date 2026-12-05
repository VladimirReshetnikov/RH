import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedMobiusRightStripLower
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFractionalVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples

/-! Transfer a lower bound on cofinal finite Möbius heads to the
original stored report slot. The finite-head denominator and the
requested observation stage are independent inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRateVertexTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedMobiusCutoffInverse (precision rootClock pays_floor)
open GaussianDyadicHyperbolaTail (threshold)
open GaussianDyadicPrefixBounds (cap)
open RetainedMobiusRightStripLower (denominator)
open RawCharacterDyadicRate (gap)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedVertexNormSamples (values values_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem strict (a b rate : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le (succ rate*b) (rate*a)) :
    Γ ⊢[PRAAx] lt b a := by
  apply Order.lt_of_mul_lt_mul_left (c := rate)
  apply lt_of_lt_of_le _ hg
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (rate*b) hb)

/-- Only one common cutoff and one compatible set of clocks are needed.
All five lower bounds on these clocks are constructed inside the proof. -/
theorem stored_of_heads (q o J k a b H j s Xmin B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hB : Γ ⊢[PRAAx] le one B) (hs : Γ ⊢[PRAAx] le (num 8*B) (unit s))
    (heads : ∀ X c p floor : PTm n, (Γ ⊢[PRAAx] le Xmin X) → (Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) →
      (Γ ⊢[PRAAx] le (num 552) c) → (Γ ⊢[PRAAx] le (precision X) p) → (Γ ⊢[PRAAx] le (num 7) p) →
      (Γ ⊢[PRAAx] lower (shortPrefix X q o c (rootClock X floor p a b j (b*H) b) p a b j (b*H) b) one B)) :
    Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J b H a j)) (succ o)) one (two*B) := by
  let Z := stage (tailIndex s zero b) zero b
  let X := Z+Xmin
  let g := observationClock s zero b
  let p := g+(precision X+num 7)
  let c := characterClock g+phasePrecisionFloor p
  let K := rootClock X g p a b j (b*H) b
  have h552 : Γ ⊢[PRAAx] le (num 552) c := le_trans (le_add_right _ _) (le_add_right _ _)
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) (le_add_left _ _)
  have pre := heads X c p g (le_add_left _ _) (le_add_left _ _) h552 (le_trans (le_add_right _ _) (le_add_left _ _)) h7
  have stored := RetainedFractionalVertexAgreement.stored_lower_from_prefix s X q o J k a b H j c K p B
    hq ho hb ha hr hj hH (.andI hq (.andI ho (.andI h552 (.andI h7 hb))))
    (le_add_right _ _) (le_add_right _ _) (pays_floor _ _ _ _ _ _ _ _) (le_add_right _ _) hk hB hs pre
  exact lower_congr ((RetainedTaylorEvaluationName.scheduled_at q o J k _).eqTrans
    (values_succ q J k _ o ho).eqSymm) (.eqRefl _) (.eqRefl _) stored

theorem denominator_positive (rate : PTm n) : Γ ⊢[PRAAx] le one (denominator rate) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  exact GaussianRationalHorner.positive_product _ _ h4
    (GaussianRationalHorner.positive_product _ _ h4 (le_trans Common.one_le_two (le_add_right two _)))

/-- A stage linear in the reciprocal exponent gap pays the Euclidean
floor and transfer errors at arbitrary nonnegative rates. -/
theorem rate_budget (rate : PTm n) : Γ ⊢[PRAAx] le (num 8*denominator rate) (unit (rate+num 10)) := by
  have U := unit_positive (Γ := Γ) rate
  have small := add_le_add_right (num 512*unit rate) (mul_le_mul_left (num 256) U)
  have more := add_le_add_right (num 768*unit rate) (zero_le (Γ := Γ) (num 256*unit rate))
  have bound : Γ ⊢[PRAAx] le (num 8*denominator rate) (num 1024*unit rate) := by
    have mid : Γ ⊢[PRAAx] le (num 8*denominator rate) (num 768*unit rate) :=
      le_congr (by unfold denominator cap; ipra_ring) (by ipra_ring) small
    exact le_trans mid (le_congr (by ipra_ring) (by ipra_ring) more)
  exact le_congr (.eqRefl _) ((congrMul (pw_numeral 2 10).eqSymm (.eqRefl _)).eqTrans
    ((mul_comm _ _).eqTrans (pw_add two rate (num 10)).eqSymm)) bound

theorem stored_at_rate (q o J k a b H j s rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hR : Γ ⊢[PRAAx] le one rate) (hg : Γ ⊢[PRAAx] le (succ rate*b) (rate*a))
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hs : Γ ⊢[PRAAx] le (num 8*denominator rate) (unit s)) :
    Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J b H a j)) (succ o)) one (two*denominator rate) := by
  have ha := strict a b rate hb hg
  apply stored_of_heads q o J k a b H j s (threshold rate two two) (denominator rate)
    hq ho hb ha hr hj hH hk (denominator_positive rate) hs
  intro X c p floor hX hc h552 hp h7
  exact RetainedMobiusRightStripLower.finite_head q o c X floor p a b j (b*H) b rate hq ho hR (.andI (le_of_lt ha) hg)
    hb hb hX hc h552 hp h7

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRateVertexTransfer
