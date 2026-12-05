import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedWeightedDyadicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalNameAgreement

/-! Compare the original retained Dirichlet prefix at a denominator-independent
cutoff with the ordinary fractional Dirichlet value name. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedRateTail

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimePrefix (source_row subst_prefixData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDyadicRowTail (cutoff finite_tail)
open GaussianMobiusHyperbola (plain_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open GeneratedExponentTables (count)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (characterClock data nameF observationClock sample_at source tailIndex)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedMobiusReciprocal (row row_at)
open RetainedWeightedDyadicRows (bounds factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_prefix (q o c K p a b u v den M : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum (shiftBody (factor none)) M
      (pairT zero (RetainedMobiusReciprocal.data q o c K p a b u v den)) ≐
      shortPrefix M q o c K p a b u v den := by
  change Γ ⊢[PRAAx] _ ≐ sum CorrectedCharacterWeightedTail.body M (ChangedLevelPrimePrefix.prefixData q o c K p a b u v den)
  refine GaussianRationalFiniteSum.sum_congr_bounded (shiftBody (factor none)) CorrectedCharacterWeightedTail.body M _ _ ?_
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh M) :: Γ.map Fm.shift
  let x := RetainedMobiusReciprocal.data (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
  have left := (plain_at (Γ := Δ) row zero x (succ i)).eqTrans
    (row_at (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (succ i))
  have right := source_row (Γ := Δ) (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i
    (Common.pos_of_one_le (Order.shift_one_le hq).wk)
  simpa only [factor,sh,Δ,i,x,Syn.shift,inst2_shiftBody,subst_pairT,RetainedMobiusReciprocal.subst_data,
    subst_prefixData,PTm.subst_zero] using left.eqTrans right.eqSymm

/-- The uniform cutoff height depends on a certified real-part gap,
instead of the denominator used to represent the argument. -/
theorem raw_tail (q o c K p a b u v den R M t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] gap R a b) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] le one R) (hM : Γ ⊢[PRAAx] le (cutoff R t) M) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix M q o c K p a b u v den)
      (shortPrefix (cutoff R t) q o c K p a b u v den) (two*(two*unit R)) (unit t) :=
  distance_congr (raw_prefix q o c K p a b u v den M hq)
    (raw_prefix q o c K p a b u v den (cutoff R t) hq) (.eqRefl _) (.eqRefl _)
    (finite_tail _ _ R two M t hR (bounds none q o c K p a b u v den zero R hq ho hc hp hb hg hd) hM)

/-- Use a common later witness cutoff only to compare against the
original value name. Its size is independent of the actual cutoff retained
in the left-hand observation. -/
theorem prefix_against_value_name (s t M q o c K p a b u v den R : PTm n)
    (hs : Γ ⊢[PRAAx] source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hg : Γ ⊢[PRAAx] gap R a b) (hR : Γ ⊢[PRAAx] le one R)
    (hM : Γ ⊢[PRAAx] le (cutoff R t) M) (hM' : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix (cutoff R t) q o c K p a b u v den)
      (ap2 nameF s (data q o a b u v den zero))
      ((two*(two*unit R))*unit s+unit t) (unit t*unit s) := by
  let C := two*(two*unit R)
  let U := unit t
  let V := unit s
  have hU := unit_positive (Γ := Γ) t
  have hV := unit_positive (Γ := Γ) s
  have raw := raw_tail q o c K p a b u v den R M t hs.andE₁ hs.andE₂.andE₁
    hs'.andE₂.andE₂.andE₁ hs'.andE₂.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hg hs'.andE₂.andE₂.andE₂.andE₂ hR hM
  have named := RawCharacterFractionalNameAgreement.prefix_against_name s M q o c K p a b u v den hs hs' hM' hC hK hP
  exact distance_congr (.eqRefl _) (sample_at s q o a b u v den zero).eqSymm
    (congrAdd (.eqRefl _) (one_mul U)) (.eqRefl _)
    (distance_triangle _ _ _ C U one V hU hV (distance_symmetric _ _ _ _ hU raw) named)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedRateTail
