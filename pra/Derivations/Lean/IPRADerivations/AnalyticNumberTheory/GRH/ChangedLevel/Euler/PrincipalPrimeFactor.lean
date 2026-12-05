import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeWeightClock
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedEulerStep

/-! The removed principal prefix is the sampled prime row times the shorter
head up to a finite row error. The absolute dyadic tail then changes both
moduli back to a single cutoff at any rational margin to the right of one. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimeFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrincipalPrimePrefix (data subst_data removed row_at partition)
open PrincipalRightUnitArithmetic (unitDirichletRow subst_unitDirichletRow unit_dirichlet_row_product)
open PrincipalTaylorCommonRowError (rawHead)
open ChangedLevelPrimeFactor (rowClock)
open ChangedLevelPrimeWeightClock (weightClockFor subst_weightClockFor reserve_pays_row)
open GaussianRationalHorner (qmul qzero qmul_canonical positive_product)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add qsub_congr qadd_sub_cancel)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply sum_canonical)
open GaussianRationalMultiples (strideBody stride_at successor_stride)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFastValueCut (distance_difference_same)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicPrefixBounds (after_cutoff_linear)
open GaussianDyadicRowTail (cutoff)
open CorrectedCharacterWeightedTail (body)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor_row (q d K p a b tp tn den i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rowClock p d (succ i) a b tp tn den) K) :
    let x := data q K p a b tp tn den
    let w := unitDirichletRow q K p d a b tp tn den
    Γ ⊢[PRAAx] distanceBounded (inst2 (strideBody body) i (pairT d x))
      (inst2 (multiplyBody body) i (pairT w x)) (num 316) (unit p) := by
  intro x w
  let r (v : PTm n) := unitDirichletRow q K p v a b tp tn den
  have turn : Γ ⊢[PRAAx] r (succ (pred (d*succ i))) ≐ r (d*succ i) := by
    ipra_congr (unitDirichletRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl q,.eqRefl K,.eqRefl p,successor_stride d i (Common.pos_of_one_le hd),.eqRefl a,.eqRefl b,.eqRefl tp,.eqRefl tn,.eqRefl den]
  have left := (stride_at (Γ := Γ) body d i x).eqTrans
    ((qadd_congr (.eqRefl _) ((row_at q K p a b tp tn den (pred (d*succ i)) hq).eqTrans turn)).eqTrans
      (qzero_add _ (qmul_canonical _ _)))
  have right := (multiply_body_at (Γ := Γ) body w i x).eqTrans (qmul_congr (.eqRefl _) (row_at q K p a b tp tn den i hq))
  have mul := unit_dirichlet_row_product q K p d (succ i) a b tp tn den hq hd (Common.one_le_succ i) hb hn hK
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ (unit_positive p) mul)

theorem removed_close (q d L K p a b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (weightClockFor L p d a b tp tn den zero) K) :
    Γ ⊢[PRAAx] distanceBounded (removed L q d K p a b tp tn den)
      (qmul (unitDirichletRow q K p d a b tp tn den) (rawHead L q K p a b tp tn den)) (L*num 316) (unit p) := by
  let x := data q K p a b tp tn den
  let w := unitDirichletRow q K p d a b tp tn den
  have rows : Γ ⊢[PRAAx] termsDistance (strideBody body) (multiplyBody body) L (pairT d x) (pairT w x) (num 316) (unit p) := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have lower : Δ ⊢[PRAAx] le (weightClockFor (sh L) (sh p) (sh d) (sh a) (sh b) (sh tp) (sh tn) (sh den) zero) (sh K) := by
      simpa only [sh,Δ,Fm.shift,Syn.shift,subst_le,subst_weightClockFor,PTm.subst_zero] using hK.shift.wk
    have clock := le_trans (reserve_pays_row (sh L) (sh p) (sh d) (sh a) (sh b) (sh tp) (sh tn) (sh den) zero i (Prf.hyp0 : Δ ⊢[PRAAx] _)) lower
    simpa only [Δ,sh,i,x,w,Syn.shift,subst_unit,subst_pairT,subst_unitDirichletRow,subst_data,PTm.subst_num] using
      factor_row (sh q) (sh d) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i
        (Order.shift_one_le hq).wk (Order.shift_one_le hd).wk (Order.shift_one_le hb).wk (Order.shift_one_le hn).wk clock
  exact distance_congr (.eqRefl _) (sum_multiply body w L x) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance _ _ L _ _ _ _ (unit_positive p) rows)

/-- Uniform tail between any two eligible prefixes at the same arbitrary
root clock. The linear dependence on the rate is essential near one. -/
theorem head_tail (q M N K p a b tp tn den R t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hm : Γ ⊢[PRAAx] le (cutoff R t) M) (hn' : Γ ⊢[PRAAx] le (cutoff R t) N) :
    Γ ⊢[PRAAx] distanceBounded (rawHead M q K p a b tp tn den) (rawHead N q K p a b tp tn den) (num 8*R) (unit t) := by
  let w := shiftBody (PrincipalWeightedDyadicRows.factor none)
  let x := pairT zero (PrincipalSampledReciprocal.data q K p a b tp tn den)
  exact distance_congr (PrincipalWeightedDyadicRows.raw_prefix q K p a b tp tn den zero M hq)
    (PrincipalWeightedDyadicRows.raw_prefix q K p a b tp tn den zero N hq) (by ipra_ring) (.eqRefl _)
    (after_cutoff_linear w x R two M N t hr (PrincipalWeightedDyadicRows.bounds none q K p a b tp tn den zero R hp hb hg hn) hm hn')

/-- Removing a prime at the common cutoff L costs at most
(16R+1)/2^t. All source, target and factor rows use the same clocks. -/
theorem same_cutoff (q d L K p a b tp tn den R t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b) (hl : Γ ⊢[PRAAx] le (cutoff R t) L)
    (hK : Γ ⊢[PRAAx] le (weightClockFor L p d a b tp tn den zero) K)
    (hP : Γ ⊢[PRAAx] le (t+binaryLength (L*num 316)) p) :
    let v := rawHead L q K p a b tp tn den
    let f := qsub qone (unitDirichletRow q K p d a b tp tn den)
    Γ ⊢[PRAAx] distanceBounded (rawHead L (q*d) K p a b tp tn den) (qmul v f) (num 16*R+one) (unit t) := by
  intro v f
  let N := d*L
  let Q := q*d
  let W := rawHead N q K p a b tp tn den
  let Y := rawHead N Q K p a b tp tn den
  let u := unitDirichletRow q K p d a b tp tn den
  let r := removed L q d K p a b tp tn den
  let D := unit t
  have hd' := Common.one_le_of_pos (prime_eq_succ_pred hd)
  have hN := le_trans hl (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right L hd'))
  have tail := head_tail q N L K p a b tp tn den R t hq hp hb hn hr hg hN hl
  have other := head_tail Q L N K p a b tp tn den R t (positive_product _ _ hq hd') hp hb hn hr hg hl hN
  have rm := removed_close q d L K p a b tp tn den hq hd' hb hn hK
  have pay : Γ ⊢[PRAAx] le ((L*num 316)*D) (one*unit p) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (le_trans
      (le_congr (.eqRefl _) (pw_add two t (binaryLength (L*num 316))).eqSymm
        (mul_le_mul_left D (binary_length_correct _).andE₁)) (unit_monotone hP))
  have err := distance_radius_mono r (qmul u v) _ _ one D (unit_positive p) (unit_positive t) pay rm
  have left : Γ ⊢[PRAAx] qsub W r ≐ Y :=
    (qsub_congr ((partition q d L K p a b tp tn den hq hd).eqTrans (qadd_commutative Y r)) (.eqRefl r)).eqTrans
      (qadd_sub_cancel r Y (sum_canonical body N (data Q K p a b tp tn den)))
  have right : Γ ⊢[PRAAx] qsub v (qmul u v) ≐ qmul v f :=
    (qsub_congr (GaussianReciprocalHorner.qmul_one_right v (sum_canonical body L (data q K p a b tp tn den))).eqSymm
      (qmul_commutative u v)).eqTrans (GaussianRationalRoundedPower.multiplication_difference v qone u)
  have near := distance_congr left right (.eqRefl _) (.eqRefl _) (distance_difference_same _ _ _ _ _ _ _ (unit_positive t) tail err)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ Y _ _ _ _ (unit_positive t) other near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimeFactor
