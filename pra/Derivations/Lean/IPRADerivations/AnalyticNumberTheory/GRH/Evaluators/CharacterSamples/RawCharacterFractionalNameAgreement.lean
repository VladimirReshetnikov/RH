import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStridedName

/-! The order-zero fractional name agrees with the original strided
Dirichlet evaluator on their entire common rational half-plane. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalNameAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power_zero qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianNameEquivalence (diagonalEquivalent crossEquivalent diagonal_to_cross)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterDyadicCycle (cycleSamplePrecision cyclePrecision)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage strideBudget)
open RawCharacterFractionalLogWeight (stride body data subst_data body_at term)
open RawCharacterFractionalLogRetiming (clocks rowBudget two_cutoff_at_refined_clocks)
open RawCharacterPrecision (cutoffClock)
open RawCharacterWeightPrecision (weightClock)
open RawCharacterPrunedSampling (shortPrefix shortCutoff)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)
open ComplexQuarticDyadicTail (dyadic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At order zero the exact finite head keeps the original summands. -/
theorem zero_head (X q o c K p l a b u v den : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum body X (data q o c K p l a b u v den zero) ≐
      shortPrefix X q o c K p a b u v den := by
  change Γ ⊢[PRAAx] sum body X (data q o c K p l a b u v den zero) ≐
    sum CorrectedCharacterWeightedTail.body X (prefixData q o c K p a b u v den)
  refine GaussianRationalFiniteSum.sum_congr_bounded RawCharacterFractionalLogWeight.body CorrectedCharacterWeightedTail.body
    X (data q o c K p l a b u v den zero) (prefixData q o c K p a b u v den) (.allI (.impI ?_))
  simp only [Syn.shift,subst_data,subst_prefixData,PTm.subst_zero]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  let A := ChangedLevelPrimeFactor.primeSample (sh q) (sh o) (sh c) (sh K) (sh p) (succ i)
    (sh a) (sh b) (sh u) (sh v) (sh den)
  have first := body_at (sh q) (sh o) (sh c) (sh K) (sh p) (sh l)
    (sh a) (sh b) (sh u) (sh v) (sh den) zero i hq'
  have eq : Δ ⊢[PRAAx] term (sh q) (sh o) (sh c) (sh K) (sh p) (sh l) (succ i)
      (sh a) (sh b) (sh u) (sh v) (sh den) zero ≐ A :=
    (qmul_congr (power_zero _) (.eqRefl A)).eqTrans
      ((qmul_commutative qone A).eqTrans (qmul_one_right A (qmul_canonical _ _)))
  have second := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    i (Common.pos_of_one_le hq')
  exact first.eqTrans (eq.eqTrans second.eqSymm)

private theorem budget_clock (s L : PTm n) : Γ ⊢[PRAAx] le (L*unit s) (unit (s+L)) :=
  le_congr (mul_comm _ _) (pw_add two s L).eqSymm
    (mul_le_mul_left (unit s) (le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)))

/-- The order-zero name compares to any suitably late literal raw
prefix, including when the cutoff and clocks are set by a different schedule. -/
theorem prefix_against_name (s M q o c K p a b u v den : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix M q o c K p a b u v den)
      (RawCharacterFractionalLogName.sample s q o a b u v den zero) one (unit s) := by
  let r := tailIndex s zero b
  let U := unit r
  let g := observationClock s zero b
  let V := unit g
  let A := stage r zero b
  let C := num 4*strideBudget zero b
  let D := A*rowBudget (r*stride zero b) zero
  let hDeadline : PTm n := phasePrecisionFloor g
  have hFloor : Γ ⊢[PRAAx] le hDeadline (characterClock g) := le_add_left _ _
  have hClocks : Γ ⊢[PRAAx] clocks g (characterClock g) c g K g p g g :=
    .andI hFloor (.andI hC (.andI (le_refl _) (.andI hK (.andI (le_refl _)
      (.andI hP (.andI (le_refl _) (le_refl _)))))))
  have hSeven : Γ ⊢[PRAAx] le (num 7) g :=
    le_trans (le_add_right (num 7) D) (le_add_left (num 7+D) (succ s))
  have hEuler : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o (characterClock g) g den :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI (le_add_right _ _) (.andI hSeven hs.andE₂.andE₂.andE₂.andE₂)))
  have cmp := two_cutoff_at_refined_clocks M A r q o (characterClock g) c g K g p g g
    a b u v den zero g hEuler hs' hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁ hClocks hM (le_refl _)
  have payC : Γ ⊢[PRAAx] le (C*unit (succ s)) U := budget_clock (succ s) C
  have payD : Γ ⊢[PRAAx] le (D*unit (succ s)) V :=
    le_trans (mul_le_mul_right (unit (succ s)) (le_add_left D (num 7)))
      (budget_clock (succ s) (num 7+D))
  have pay : Γ ⊢[PRAAx] le ((C*V+D*U)*unit (succ s)) (two*(U*V)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (Common.add_le_add (mul_le_mul_right V payC) (mul_le_mul_right U payD))
  have near := distance_radius_mono _ _ _ _ _ _ (positive_product U V (unit_positive r) (unit_positive g))
    (unit_positive (succ s)) pay cmp
  have read := zero_head M q o c K p g a b u v den hs.andE₁
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive (succ s)) (unit_positive s)
      (le_congr (.eqRefl _) ((mul_comm two (unit s)).eqTrans ((pw_succ two s).eqSymm.eqTrans (one_mul _).eqSymm))
        (le_refl (two*unit s))) near)

private theorem cofinal_against_name (s q o a b u v den R strideLength : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v den R strideLength)
    (hStrict : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q o a b u v den R strideLength))
      (ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero))
      two (unit s) := by
  let A := stage (tailIndex s zero b) zero b
  let g := observationClock s zero b
  let t := s+A+(g+num 552)
  let T := strideLength*RawCharacterStridedName.stage t q R strideLength
  let p := cutoffClock q T
  let c := cycleSamplePrecision q p
  let K := weightClock q T
  let M := shortCutoff q T
  have hq := hs.andE₁
  have ho := hs.andE₂.andE₁
  have hb := hs.andE₂.andE₂.andE₁
  have hd := hs.andE₂.andE₂.andE₂.andE₂.andE₁
  have hStride := hs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hst : Γ ⊢[PRAAx] le s t := le_trans (le_add_right s A) (le_add_right _ _)
  let W := RawCharacterStridedName.stage t q R strideLength
  have htT : Γ ⊢[PRAAx] le t T :=
    le_trans (le_add_right t _) (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W hStride))
  have hTp : Γ ⊢[PRAAx] le T p :=
    le_trans (le_congr (one_mul T) (.eqRefl _)
      (mul_le_mul_right T (le_trans Common.one_le_two (le_succ_self two)))) (le_add_left _ _)
  have hg552 : Γ ⊢[PRAAx] le (g+num 552) p := le_trans (le_add_left _ _) (le_trans htT hTp)
  have hpC : Γ ⊢[PRAAx] le p (cyclePrecision q p) := le_add_left _ _
  have capC : Γ ⊢[PRAAx] le (characterClock g) c := by
    change Γ ⊢[PRAAx] le (num 552+phasePrecisionFloor g) (phasePrecisionFloor (cyclePrecision q p))
    unfold phasePrecisionFloor
    exact le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 526) (le_trans hg552 hpC))
  have hp0 : Γ ⊢[PRAAx] le g p := le_trans (le_add_right _ _) hg552
  have c0 : Γ ⊢[PRAAx] le (num 552) c := le_trans (le_add_right _ _) capC
  have p0 : Γ ⊢[PRAAx] le (num 7) p :=
    le_trans (le_of_eq_add (d := num 545) (by ipra_ring)) (le_trans (le_add_left _ _) hg552)
  have hEuler : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den :=
    .andI hq (.andI ho (.andI c0 (.andI p0 hd)))
  have hFraction : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den :=
    .andI hq (.andI ho (.andI hb (.andI hStrict hd)))
  have hM : Γ ⊢[PRAAx] le A M :=
    le_trans (le_trans (le_add_left A s) (le_trans (le_add_right _ _) htT))
      (RawCharacterCofinalTail.cutoff_cofinal q T hq)
  have near := prefix_against_name s M q o c K p a b u v den hFraction hEuler hM capC
    (le_trans hp0 (le_add_right _ _)) hp0
  have later := RawCharacterStridedName.later_sample s t q o a b u v den R strideLength hs hst
  have transported : Γ ⊢[PRAAx] distanceBounded
      (RawCharacterStridedName.sample s q o a b u v den R strideLength)
      (RawCharacterFractionalLogName.sample s q o a b u v den zero) two (unit s) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ (unit_positive s)
        (distance_symmetric _ _ _ _ (unit_positive s) later) near)
  exact distance_congr (RawCharacterStridedName.sample_at s q o a b u v den R strideLength).eqSymm
    (RawCharacterFractionalLogName.sample_at s q o a b u v den zero).eqSymm (.eqRefl _) (.eqRefl _) transported

theorem cross_agreement (q o a b u v den R strideLength : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v den R strideLength)
    (hStrict : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] crossEquivalent RawCharacterStridedName.nameF RawCharacterFractionalLogName.nameF
      (RawCharacterStridedName.data q o a b u v den R strideLength)
      (RawCharacterFractionalLogName.data q o a b u v den zero) := by
  have hf := RawCharacterStridedName.name_pointCN q o a b u v den R strideLength hs
  have hg := RawCharacterFractionalLogName.name_pointCN q o a b u v den zero
    (.andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI hs.andE₂.andE₂.andE₁
      (.andI hStrict hs.andE₂.andE₂.andE₂.andE₂.andE₁))))
  refine diagonal_to_cross _ _ _ _ hf hg (.allI ?_)
  let sh (t : PTm n) := Syn.shift t
  have hs' : Γ.map Fm.shift ⊢[PRAAx] RawCharacterStridedName.source (sh q) (sh o) (sh a) (sh b)
      (sh u) (sh v) (sh den) (sh R) (sh strideLength) := by
    simpa only [sh,Fm.shift,Syn.shift,RawCharacterStridedName.subst_source] using hs.shift
  simpa only [diagonalEquivalent,sh,Syn.shift,RawCharacterStridedName.subst_data,
    RawCharacterFractionalLogName.subst_data,PTm.subst_zero] using
    cofinal_against_name (var 0) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v)
      (sh den) (sh R) (sh strideLength) hs' (Order.shift_lt hStrict)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalNameAgreement
