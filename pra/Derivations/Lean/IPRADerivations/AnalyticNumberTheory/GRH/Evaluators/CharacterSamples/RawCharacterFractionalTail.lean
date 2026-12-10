import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Uniform finite tails of the actual retained Dirichlet sampler at a
rational real part strictly above one, with an explicit dyadic cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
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

private theorem clipped_upper (M b t : PTm n) : Γ ⊢[PRAAx] le (clipped M b t) (cutoff b t) :=
  (le_total M (cutoff b t)).orE (le_congr (clipped_end M b t Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0)
    (le_congr (clipped_at M b t Prf.hyp0).eqSymm (.eqRefl _) (le_refl _))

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
  exact sum_index_congr body (by
    ipra_congr (clipped (var 0) (var 1) (var 2) : PTm 3) with
      [fst_pair M (pairT b x), (congrFst sub).eqTrans (fst_pair b x), .eqRefl t])
    ((congrSnd sub).eqTrans (snd_pair b x))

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
  · ipra_radius_mono (distance_refl_zero (sum body M x) (unit t) (by ipra_metric_pos)) with
      [sum_index_congr body (clipped_end M b (succ t) (le_trans (Prf.hyp0 : (le M S :: Γ) ⊢[PRAAx] _) step.wk)) (.eqRefl x),
       sum_index_congr body (clipped_end M b t (Prf.hyp0 : (le M S :: Γ) ⊢[PRAAx] _)) (.eqRefl x)]
  · let Δ := le S M :: Γ
    have hm : Δ ⊢[PRAAx] le S M := Prf.hyp0
    have hs : Δ ⊢[PRAAx] le S T := (le_total M (cutoff b (succ t))).orE
      (le_congr (.eqRefl _) (clipped_end M b (succ t) Prf.hyp0).eqSymm hm.wk)
      (le_congr (.eqRefl _) (clipped_at M b (succ t) Prf.hyp0).eqSymm step.wk.wk)
    let L := monus T S
    have hL : Δ ⊢[PRAAx] le L (unit b*S) := le_trans (Common.monus_le_self T S)
      (le_congr (.eqRefl _) (next_cutoff b t) (clipped_upper M b (succ t)))
    have widened := bounded_radius_mono _ _ _ (two*unit b) (unit t) (by ipra_metric_pos) (by ipra_metric_pos)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (unit b*unit t)
        (by ipra_le! : Δ ⊢[PRAAx] le (num 17) (two*num 16))))
      (RawCharacterFractionalBlock.scaled_block_bound q o c K p a b u v den S L t (unit b)
        hq.wk ho.wk hc.wk hp.wk hb.wk ha.wk hd.wk (le_refl _) hL)
    have equal := (qsub_congr ((sum_index_congr body (eq_add_of_le hs) (.eqRefl x)).eqTrans
      (GaussianRationalMatrixFiniteSums.sum_split body S L x))
      (sum_index_congr body (clipped_at M b t hm) (.eqRefl x))).eqTrans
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
    unfold geometricPathRows
    ipra_enter [hlt] with [hq, ho, hc, hp, hb, ha, hd]
      using [x, y, C, subst_count, PTm.subst_num, subst_pairT, subst_prefixData, subst_unit,
        PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero]
    let k := Syn.shift t + var 0
    let z := prefixData (Syn.shift q) (Syn.shift o) (Syn.shift c) (Syn.shift K) (Syn.shift p)
      (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den)
    have h := path_step (Syn.shift q) (Syn.shift o) (Syn.shift c) (Syn.shift K) (Syn.shift p)
      (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den) (Syn.shift M) k
      hq ho hc hp hb ha hd
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have prev := path_at (Γ := Δ) (Syn.shift M) (Syn.shift b) k z
    have next := (congrInst2 (Γ := Δ) path (add_succ (Syn.shift t) (var 0)) (.eqRefl _)).eqTrans
      (path_at (Γ := Δ) (Syn.shift M) (Syn.shift b) (succ k) z)
    dsimp only [Δ, k, z, Syn.shift] at h next prev
    ipra_dist_congr h with [next, prev]
  have dist := geometric_path_bound path y t M C rows
  have hmend : Γ ⊢[PRAAx] le M (cutoff b (t+M)) :=
    le_trans (le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow M)) (pw_le_pw_exp (Common.one_le_succ one)
      (le_trans (le_add_left M t) (le_congr (Common.mul_one_right (t+M)) (.eqRefl _) (mul_le_mul_left (t+M) hb))))
  dsimp only [C] at dist
  ipra_radius_mono dist with
    [(path_at M b (t+M) x).eqTrans (sum_index_congr body (clipped_end M b (t+M) hmend) (.eqRefl x)),
     (path_at M b t x).eqTrans (sum_index_congr body (clipped_at M b t hm) (.eqRefl x)),
     mul_le_mul_left (num 4*unit b*unit t)
       (le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive M)).eqSymm (le_succ_self _)),
     pw_add two t M]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalTail
