import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Uniform finite tails of the actual retained Dirichlet sampler at a
rational real part strictly above one, with an explicit dyadic cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GeneratedExponentTables (count subst_count)
open CorrectedCharacterWeightedTail (body)
open ChangedLevelPrimePrefix (prefixData subst_prefixData)
open ComplexQuarticDyadicTail (geometricPathRows geometric_path_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For the exponent gap of at least 1/b, advance b ordinary dyadic
scales for each new unit of tail precision. -/
def cutoff (b t : PTm n) : PTm n := unit (t*b)
ipra_subst cutoff [subst_unit,PTm.subst_mul]

private def clipped (M b t : PTm n) : PTm n := monus M (monus M (cutoff b t))
ipra_subst clipped [subst_cutoff,PTm.subst_monus]

private theorem clipped_end (M b t : PTm n) (h : Γ ⊢[PRAAx] le M (cutoff b t)) :
    Γ ⊢[PRAAx] clipped M b t ≐ M := (congrMonus (.eqRefl _) h).eqTrans (monus_zero M)

private theorem clipped_at (M b t : PTm n) (h : Γ ⊢[PRAAx] le (cutoff b t) M) :
    Γ ⊢[PRAAx] clipped M b t ≐ cutoff b t := Common.monus_monus_of_le h

private theorem clipped_upper (M b t : PTm n) : Γ ⊢[PRAAx] le (clipped M b t) (cutoff b t) := by
  refine (le_total M (cutoff b t)).orE ?_ ?_
  · exact le_congr (clipped_end M b t Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
  · exact le_congr (clipped_at M b t Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

private theorem next_cutoff (b t : PTm n) :
    Γ ⊢[PRAAx] cutoff b (succ t) ≐ unit b * cutoff b t :=
  (congrAp2 powF (succ_mul t b) (.eqRefl _)).eqTrans ((pw_add two (t*b) b).eqTrans (mul_comm _ _))

private def path : PTm 2 :=
  let y : PTm 2 := var 1
  sum body (clipped (fstT y) (fstT (sndT y)) (var 0)) (sndT (sndT y))

private theorem path_at (M b t x : PTm n) :
    Γ ⊢[PRAAx] inst2 path t (pairT M (pairT b x)) ≐ sum body (clipped M b t) x := by
  simp only [inst2,path,GaussianRationalFiniteSum.subst_sum,subst_clipped,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have sub := snd_pair (Γ := Γ) M (pairT b x)
  have ci : Γ ⊢[PRAAx] clipped (fstT (pairT M (pairT b x))) (fstT (sndT (pairT M (pairT b x)))) t ≐ clipped M b t := by
    ipra_congr (clipped (var 0) (var 1) (var 2) : PTm 3) with
      [fst_pair M (pairT b x),(congrFst sub).eqTrans (fst_pair b x),.eqRefl t]
  exact sum_index_congr body ci ((congrSnd sub).eqTrans (snd_pair b x))

private theorem path_step (q o c K p a b u v den M t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den) :
    let x := prefixData q o c K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (sum body (clipped M b (succ t)) x) (sum body (clipped M b t) x)
      (two*unit b) (unit t) := by
  let x := prefixData q o c K p a b u v den
  let S := cutoff b t
  let T := clipped M b (succ t)
  have step : Γ ⊢[PRAAx] le S (cutoff b (succ t)) := pw_le_pw_exp (Common.one_le_succ one) (mul_le_mul_right b (le_succ_self t))
  refine (le_total M S).orE ?_ ?_
  · let Δ := le M S :: Γ
    have before := sum_index_congr body (clipped_end M b t (Prf.hyp0 : Δ ⊢[PRAAx] _)) (.eqRefl x)
    have after := sum_index_congr body (clipped_end M b (succ t) (le_trans Prf.hyp0 step.wk)) (.eqRefl x)
    exact distance_congr after.eqSymm before.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive _) (zero_le _) (distance_refl_zero _ _ (unit_positive _)))
  · let Δ := le S M :: Γ
    have hm : Δ ⊢[PRAAx] le S M := Prf.hyp0
    have hs : Δ ⊢[PRAAx] le S T := by
      refine (le_total M (cutoff b (succ t))).orE ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_end M b (succ t) Prf.hyp0).eqSymm hm.wk
      · exact le_congr (.eqRefl _) (clipped_at M b (succ t) Prf.hyp0).eqSymm step.wk.wk
    let L := monus T S
    have last : Δ ⊢[PRAAx] T ≐ S+L := eq_add_of_le hs
    have hL : Δ ⊢[PRAAx] le L (unit b*S) := le_trans (Common.monus_le_self T S)
      (le_congr (.eqRefl _) (next_cutoff b t) (clipped_upper M b (succ t)))
    have rng := RawCharacterFractionalBlock.scaled_block_bound q o c K p a b u v den S L t (unit b)
      hq.wk ho.wk hc.wk hp.wk hb.wk ha.wk hd.wk (le_refl _) hL
    have widened := bounded_radius_mono _ _ _ (two*unit b) (unit t)
      (positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)) (unit_positive _)
      (le_congr (by ipra_ring) (by ipra_ring)
        (mul_le_mul_right (unit b*unit t) (le_of_eq_add (d := num 15) (by ipra_ring) :
          Δ ⊢[PRAAx] le (num 17) (two*num 16)))) rng
    have add := (sum_index_congr body last (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split body S L x)
    have equal := (qsub_congr add (sum_index_congr body (clipped_at M b t hm) (.eqRefl x))).eqTrans
      (qadd_sub_cancel (sum body S x) (sum (offB body) L (pairT S x)) (sum_canonical _ _ _))
    exact bound_congr equal.eqSymm (.eqRefl _) (.eqRefl _) widened

/-- From the fixed cutoff through any later finite endpoint, the actual
retained prefix changes by at most 4·2^b / 2^t, at every a/b>1.
The estimate is uniform in the ordinate, root clock, and endpoint. -/
theorem finite_tail (q o c K p a b u v den M t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hm : Γ ⊢[PRAAx] le (cutoff b t) M) :
    let x := prefixData q o c K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (sum body M x) (sum body (cutoff b t) x) (num 4*unit b) (unit t) := by
  let x := prefixData q o c K p a b u v den
  let y := pairT M (pairT b x)
  let C := two*unit b
  have rows : Γ ⊢[PRAAx] geometricPathRows path y t M C := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh M) :: Γ.map Fm.shift
    let k := sh t+j
    let z := prefixData (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    have live : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
      simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk
    have char : Δ ⊢[PRAAx] le (num 552) (sh c) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hc).wk
    have phase : Δ ⊢[PRAAx] le (num 7) (sh p) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk
    have h := path_step (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (sh M) k
      (Order.shift_one_le hq).wk live char phase (Order.shift_one_le hb).wk (Order.shift_lt ha).wk (Order.shift_one_le hd).wk
    have advance := congrInst2 (Γ := Δ) path (add_succ (sh t) j) (.eqRefl (pairT (sh M) (pairT (sh b) z)))
    have prev := path_at (Γ := Δ) (sh M) (sh b) k z
    have next := advance.eqTrans (path_at (sh M) (sh b) (succ k) z)
    simpa only [Δ,k,j,z,sh,Syn.shift,y,x,C,subst_pairT,subst_prefixData,subst_unit,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
      using distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _) h
  have dist := geometric_path_bound path y t M C rows
  have hmend : Γ ⊢[PRAAx] le M (cutoff b (t+M)) := by
    have l := le_trans (le_add_left M t) (le_congr (Common.mul_one_right (t+M)) (.eqRefl _) (mul_le_mul_left (t+M) hb))
    exact le_trans (le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow M))
      (pw_le_pw_exp (Common.one_le_succ one) l)
  have left := (path_at M b (t+M) x).eqTrans (sum_index_congr body (clipped_end M b (t+M) hmend) (.eqRefl x))
  have right := (path_at M b t x).eqTrans (sum_index_congr body (clipped_at M b t hm) (.eqRefl x))
  have sharp := distance_congr left right (.eqRefl _) (.eqRefl _) dist
  have before : Γ ⊢[PRAAx] le (pred (unit M)) (unit M) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive M)).eqSymm (le_succ_self _)
  apply distance_radius_mono _ _ _ _ (num 4*unit b) (unit t) (unit_positive (t+M)) (unit_positive t) _ sharp
  have pay := mul_le_mul_left (num 4*unit b*unit t) before
  have l : Γ ⊢[PRAAx] num 4*unit b*unit t*pred (unit M) ≐ (two*C*pred (unit M))*unit t := by
    dsimp only [C]; ipra_ring
  have r : Γ ⊢[PRAAx] num 4*unit b*unit t*unit M ≐ (num 4*unit b)*(unit t*unit M) := by ipra_ring
  exact le_congr l (r.eqTrans (congrMul (.eqRefl _) (pw_add two t M).eqSymm)) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalTail
