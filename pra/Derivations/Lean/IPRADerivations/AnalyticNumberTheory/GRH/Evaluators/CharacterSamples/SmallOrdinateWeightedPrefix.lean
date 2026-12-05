import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallOrdinatePrefix
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared
import IPRADerivations.Core.SumSplit

/-! Retain root-weight decay in the signed comparison of the original
Dirichlet samples. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateWeightedPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr sum_succ sum_zero sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open ComplexQuarticVariation (weight weight_bound)
open GeneratedExponentTables (count subst_count)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimePrefix (prefixData source_row subst_prefixData)
open RawCharacterPrunedSampling (shortPrefix)
open CorrectedCharacterWeightedTail (body)
open PrincipalPoleOrdinateFloor (height)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal root weight is at most 2^-T from index 2^(2T), for any
positive rational real part at least one half. -/
theorem weight_decay (K a b N T : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hN : Γ ⊢[PRAAx] le (unit (two*T)) N) :
    Γ ⊢[PRAAx] bounded (weight K a b N) one (unit T) := by
  let W := rootWeight K a b N
  let S := unit T
  have exponent : Γ ⊢[PRAAx] le (T*b) ((two*T)*a) :=
    le_congr (mul_comm _ _) (by ipra_ring) (mul_le_mul_right T half)
  have base : Γ ⊢[PRAAx] le (pw S b) (pw N a) :=
    le_trans (le_congr (pw_pow two T b).eqSymm (pw_pow two (two*T) a).eqSymm
      (pw_le_pw_exp Common.one_le_two exponent)) (pw_le_pw a hN)
  have power : Γ ⊢[PRAAx] le (pw (S*W) b) (pw (unit K) b) :=
    le_congr ((pw_mul_bases S W b).eqTrans (mul_comm _ _)).eqSymm (pw_pow two K b).eqSymm
      (le_trans (mul_le_mul_left (pw W b) base) (rw_spec_le K a b N hb))
  have pos := Common.pos_of_one_le hb
  have clear := PowerCleared.pw_le_cancel
    (le_congr (congrAp2 powF pos (.eqRefl _)) (congrAp2 powF pos (.eqRefl _)) power)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive K) (unit_positive T)
    (le_congr (mul_comm _ _) (one_mul _).eqSymm clear) (weight_bound K a b N)

private def splitLaw (f : PTm 2) (u x j : PTm n) : Fm PTm n :=
  sum f (u+j) x ≐ qadd (sum f u x) (sum (offB f) j (pairT u x))

ipra_subst splitLaw

private theorem split_gaussian_sum (f : PTm 2) (u x j : PTm n) : Γ ⊢[PRAAx] splitLaw f u x j := by
  have all : Γ ⊢[PRAAx] .all (splitLaw f (Syn.shift u) (Syn.shift x) (var 0)) := by
    ipra_qfind (trivial) [subst_splitLaw]
    · exact (sum_index_congr f (add_zero u) (.eqRefl x)).eqTrans
        ((GaussianReciprocalHorner.qadd_zero_right _ (sum_canonical f u x)).eqSymm.eqTrans
          (qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero _ _).eqSymm))
    · let U := Syn.shift u
      let X := Syn.shift x
      let i : PTm (n+1) := var 0
      let Δ := splitLaw f U X i :: Γ.map Fm.shift
      have p := (sum_index_congr (Γ := Δ) f (add_succ U i) (.eqRefl X)).eqTrans (GaussianRationalFiniteSum.sum_succ f (U+i) X)
      have q := (GaussianRationalFiniteSum.sum_succ (Γ := Δ) (offB f) i (pairT U X)).eqTrans
        (qadd_congr (.eqRefl _) (inst2_offB_pair f i U X))
      exact p.eqTrans ((qadd_congr Prf.hyp0 (.eqRefl _)).eqTrans
        ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans (qadd_congr (.eqRefl _) q.eqSymm)))
  simpa only [subst_splitLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j

private theorem row_with_decay (q o c K p a b tp tn den i s k T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a))
    (hi : Γ ⊢[PRAAx] le (unit (two*T)) (succ i))
    (phase : Γ ⊢[PRAAx] distanceBounded (ComplexPhase.sample p (succ i) tp tn den)
      (ComplexPhase.sample p (succ i) tn tn den) one (unit k)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 body i (prefixData q o c K p a b tp tn den))
      (inst2 body i (prefixData q o c K p a b tn tn den)) two (unit T*unit k) := by
  let x := sample q o c (succ i)
  have cap : Γ ⊢[PRAAx] bounded x two one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive s) (le_refl one)
      (by have pos := unit_positive (Γ := Γ) s; ipra_le sl pos)
      (sample_bound q o c (succ i) s (Common.pos_of_one_le hq) ho hc)
  have weight := weight_decay K a b (succ i) T hb half hi
  have hE := positive_product (Γ := Γ) (unit T) (unit k) (unit_positive T) (unit_positive k)
  have delta := distance_mul_left (le_refl one) hE cap
    (distance_mul_left (unit_positive T) (unit_positive k) weight phase)
  exact distance_congr (source_row q o c K p a b tp tn den i (Common.pos_of_one_le hq)).eqSymm
    (source_row q o c K p a b tn tn den i (Common.pos_of_one_le hq)).eqSymm
    (by ipra_ring) (one_mul _) delta

/-- Compare the exact signed observation with the real one at identical
clocks. The late rows beyond 2^(2T) carry a further weight factor 2^-T. -/
theorem short_prefix (N q o c K p a b tp tn den s k L W T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (hden : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a))
    (cut : Γ ⊢[PRAAx] le N (unit L)) (start : Γ ⊢[PRAAx] le (unit (two*T)) N)
    (band : Γ ⊢[PRAAx] le (W*height tp tn) den) (room : Γ ⊢[PRAAx] le (num 3*L*unit k) W) :
    let U := unit (two*T)
    Γ ⊢[PRAAx] distanceBounded (shortPrefix N q o c K p a b tp tn den)
      (shortPrefix N q o c K p a b tn tn den) ((U*two)*unit T+monus N U*two) (unit T*unit k) := by
  intro U
  let x := prefixData q o c K p a b tp tn den
  let y := prefixData q o c K p a b tn tn den
  let m := monus N U
  let f := offB body
  let E := unit T*unit k
  have e := positive_product _ _ (unit_positive (Γ := Γ) T) (unit_positive k)
  have nearHead := SmallOrdinatePrefix.short_prefix U q o c K p a b tp tn den s k L W hq ho hc hden
    (le_trans start cut) band room
  have head := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (unit k) (unit T))
    (distance_radius_scale (unit_positive k) (unit_positive T) nearHead)
  have rows : Γ ⊢[PRAAx] termsDistance f f m (pairT U x) (pairT U y) two E := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let i := sh U+j
    let Δ := lt j (sh m) :: Γ.map Fm.shift
    have before : Δ ⊢[PRAAx] lt i (sh N) := by
      have split : Δ ⊢[PRAAx] sh U+sh m ≐ sh N := by
        simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,PTm.subst_add] using (eq_add_of_le start).eqSymm.shift.wk
      exact lt_congr (.eqRefl _) split
        (le_congr (add_succ (sh U) j) (.eqRefl _)
          (add_le_add_left (sh U) (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh m))))
    have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
    have ho' : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
      simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk
    have hc' : Δ ⊢[PRAAx] le (phaseClock (sh s)) (sh c) := by
      simpa only [sh,Syn.shift,phaseClock,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
        PTm.subst_add,PTm.subst_num] using (Order.shift_le hc).wk
    have hb' : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le hb).wk
    have half' : Δ ⊢[PRAAx] le (sh b) (two*(sh a)) := by
      simpa only [sh,Syn.shift,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] using (Order.shift_le half).wk
    have beginAt : Δ ⊢[PRAAx] le (unit (two*sh T)) (succ i) := by
      simpa only [i,U,sh,Syn.shift,subst_unit,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] using
        (le_trans (le_add_right (sh U) j) (le_succ_self i) : Δ ⊢[PRAAx] le (sh U) (succ i))
    have cap : Δ ⊢[PRAAx] le (succ i) (unit (sh L)) := le_trans before (by
      simpa only [sh,Syn.shift,subst_unit] using (Order.shift_le cut).wk)
    have width : Δ ⊢[PRAAx] le (sh W*height (sh tp) (sh tn)) (sh den) := by
      simpa only [sh,Syn.shift,height,Foundations.GapDecision.zabs,Probability.Variance.ad,PTm.subst_mul,
        PTm.subst_add,PTm.subst_monus] using (Order.shift_le band).wk
    have fits : Δ ⊢[PRAAx] le (num 3*sh L*unit (sh k)) (sh W) := by
      simpa only [sh,Syn.shift,subst_unit,PTm.subst_mul,PTm.subst_num] using (Order.shift_le room).wk
    have phase := SmallOrdinatePhase.sample_dyadic (sh p) (succ i) (sh tp) (sh tn) (sh den) (sh L) (sh W) (sh k)
       (.andI (Common.one_le_succ i) (Order.shift_one_le hden).wk) cap width fits
    let X := prefixData (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den)
    let Y := prefixData (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tn) (sh tn) (sh den)
    have row := row_with_decay (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i
      (sh s) (sh k) (sh T) hq' ho' hc' hb' half' beginAt phase
    simpa only [Δ,f,x,y,X,Y,i,j,sh,Syn.shift,subst_pairT,subst_prefixData,E,PTm.subst_mul,subst_unit,
      two,one,PTm.subst_succ,PTm.subst_zero] using
      distance_congr (inst2_offB_pair body j (sh U) X).eqSymm (inst2_offB_pair body j (sh U) Y).eqSymm
        (.eqRefl _) (.eqRefl _) row
  have tail := sum_distance f f m (pairT U x) (pairT U y) two E e rows
  have sumEq (z : PTm n) : Γ ⊢[PRAAx] sum body N z ≐
      qadd (sum body U z) (sum f m (pairT U z)) :=
    (sum_index_congr body (eq_add_of_le start) (.eqRefl z)).eqTrans (split_gaussian_sum body U z m)
  exact distance_congr (sumEq x).eqSymm (sumEq y).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ e head tail)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateWeightedPrefix
