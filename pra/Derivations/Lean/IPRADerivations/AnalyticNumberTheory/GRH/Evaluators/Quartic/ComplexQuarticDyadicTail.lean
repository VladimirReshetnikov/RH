import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticShellTail

/-!
# Finite complex quartic tails from aligned dyadic cutoffs

A whole-period shell begins at a cutoff multiple `2^(2t)` and ends at
most at the next dyadic shell. Clip each successive cutoff at the
requested terminal multiple. The shell errors sum geometrically with
both precisions and the evaluator's actual observations retained.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticDyadicTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexQuarticEvaluator (finiteValue)

variable {k : Nat} {Γ : List (Fm PTm k)}

def dyadic (t : PTm k) : PTm k := unit (two*t)
def clipped (M t : PTm k) : PTm k := monus M (monus M (dyadic t))

ipra_subst dyadic [GaussianCoefficientNameBounds.subst_unit]
ipra_subst clipped

/-- The constant in the one-shell estimate on the modulus-aligned clock. -/
def cost (m R : PTm k) : PTm k := num 4*qchP m*(num 3+(num 3*qchP m)*(num 9*R+two))

ipra_subst cost [qchP]

theorem clipped_terminal (M t : PTm k) (hM : Γ ⊢[PRAAx] le M (dyadic t)) :
    Γ ⊢[PRAAx] clipped M t ≐ M :=
  (congrMonus (.eqRefl _) hM).eqTrans (monus_zero M)

theorem clipped_clock (M t : PTm k) (h : Γ ⊢[PRAAx] le (dyadic t) M) :
    Γ ⊢[PRAAx] clipped M t ≐ dyadic t := Common.monus_monus_of_le h

theorem clipped_upper (M t : PTm k) : Γ ⊢[PRAAx] le (clipped M t) (dyadic t) := by
  refine (le_total M (dyadic t)).orE ?_ ?_
  · exact le_congr (clipped_terminal M t Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
  · exact le_congr (clipped_clock M t Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

theorem dyadic_monotone {s t : PTm k} (h : Γ ⊢[PRAAx] le s t) : Γ ⊢[PRAAx] le (dyadic s) (dyadic t) :=
  GaussianExponentialReference.unit_monotone (mul_le_mul_left two h)

theorem dyadic_succ (t : PTm k) : Γ ⊢[PRAAx] dyadic (succ t) ≐ dyadic t+num 3*dyadic t :=
  (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*succ t ≐ two*t+two) (.eqRefl _)).eqTrans
    ((pw_add two (two*t) two).eqTrans
      ((congrMul (.eqRefl _) ((pw_succ two one).eqTrans ((congrMul (pw_one two) (.eqRefl _)).eqTrans (by ipra_ring)))).eqTrans
        (show Γ ⊢[PRAAx] dyadic t*num 4 ≐ dyadic t+num 3*dyadic t by ipra_ring)))

theorem clipped_lower (M t L : PTm k) (hLM : Γ ⊢[PRAAx] le L M)
    (hLd : Γ ⊢[PRAAx] le L (dyadic t)) : Γ ⊢[PRAAx] le L (clipped M t) := by
  refine (le_total M (dyadic t)).orE ?_ ?_
  · exact le_congr (.eqRefl _) (clipped_terminal M t Prf.hyp0).eqSymm hLM.wk
  · exact le_congr (.eqRefl _) (clipped_clock M t Prf.hyp0).eqSymm hLd.wk

theorem clipped_step_room (M t : PTm k) (h : Γ ⊢[PRAAx] le (dyadic t) M) :
    Γ ⊢[PRAAx] le (monus (clipped M (succ t)) (dyadic t)) (num 3*dyadic t) :=
  le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _)
    (le_congr (eq_add_of_le (clipped_lower M (succ t) (dyadic t) h (dyadic_monotone (le_succ_self t))))
      (dyadic_succ t) (clipped_upper M (succ t))))

private theorem pred_unit_succ (j : PTm k) : Γ ⊢[PRAAx] pred (unit (succ j)) ≐ two*pred (unit j)+one :=
  (congrPred ((pw_succ two j).eqTrans
    ((congrMul (Common.pos_of_one_le (unit_positive (Γ := Γ) j)) (.eqRefl _)).eqTrans
      (show Γ ⊢[PRAAx] succ (pred (unit j))*two ≐ succ (two*pred (unit j)+one) by ipra_ring)))).eqTrans (pred_succ _)

private theorem twice_unit (t j : PTm k) : Γ ⊢[PRAAx] unit (t+succ j) ≐ two*unit (t+j) :=
  (congrAp2 powF (add_succ t j) (.eqRefl _)).eqTrans ((pw_succ two (t+j)).eqTrans (mul_comm _ _))

theorem geometric_step (z y x C t j : PTm k)
    (recent : Γ ⊢[PRAAx] distanceBounded z y C (unit (t+j)))
    (prior : Γ ⊢[PRAAx] distanceBounded y x (two*C*pred (unit j)) (unit (t+j))) :
    Γ ⊢[PRAAx] distanceBounded z x (two*C*pred (unit (succ j))) (unit (t+succ j)) := by
  let U := unit (t+j)
  let A := C+two*C*pred (unit j)
  have hU := unit_positive (Γ := Γ) (t+j)
  have numEq : Γ ⊢[PRAAx] two*C*pred (unit (succ j)) ≐ two*A :=
    (congrMul (.eqRefl _) (pred_unit_succ j)).eqTrans (by dsimp only [A]; ipra_ring)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive (t+succ j))
    (le_congr (congrMul (.eqRefl _) (twice_unit (Γ := Γ) t j)).eqSymm (congrMul numEq (.eqRefl _)).eqSymm
      (le_of_eq_add (d := zero) (by dsimp only [A, U]; ipra_ring)))
    (distance_triangle_same z y x C (two*C*pred (unit j)) U hU recent prior)

/-- Adjacent observations of a primitive-recursive path on consecutively
finer dyadic denominators. -/
def geometricPathRows (f : PTm 2) (x t steps C : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift steps) ⟶
    distanceBounded (inst2 f (Syn.shift t+succ (var 0)) (Syn.shift x))
      (inst2 f (Syn.shift t+var 0) (Syn.shift x)) (Syn.shift C) (unit (Syn.shift t+var 0)))

private def pathLaw (f : PTm 2) (x t steps C j : PTm k) : Fm PTm k :=
  le j steps ⟶ distanceBounded (inst2 f (t+j) x) (inst2 f t x)
    (two*C*pred (unit j)) (unit (t+j))

ipra_subst geometricPathRows [GaussianCoefficientNameBounds.subst_unit, Syn.subst_shift, Syn.shift_subst]
ipra_subst pathLaw [GaussianCoefficientNameBounds.subst_unit]

private theorem path_step_at (f : PTm 2) (x t steps C j : PTm k)
    (h : Γ ⊢[PRAAx] geometricPathRows f x t steps C) (hj : Γ ⊢[PRAAx] lt j steps) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f (t+succ j) x) (inst2 f (t+j) x) C (unit (t+j)) :=
  .impE (by
    simpa only [Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_distanceBounded, subst_inst2,
      GaussianCoefficientNameBounds.subst_unit, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE j) hj

/-- The exact finite dyadic telescope keeps the finite geometric
numerator and the last dyadic denominator. -/
theorem geometric_path_bound (f : PTm 2) (x t steps C : PTm k)
    (h : Γ ⊢[PRAAx] geometricPathRows f x t steps C) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f (t+steps) x) (inst2 f t x) (two*C*pred (unit steps)) (unit (t+steps)) := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm k) := Syn.shift v
  have hs : Δ ⊢[PRAAx] geometricPathRows f (sh x) (sh t) (sh steps) (sh C) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_geometricPathRows] using h.shift
  have all : Γ ⊢[PRAAx] .all (pathLaw f (sh x) (sh t) (sh steps) (sh C) (var 0)) := by
    ipra_qfind (by simp [pathLaw, distanceBounded, bounded, RationalArgmin.rationalLE, Fm.QF, le_QF]) [sh, subst_pathLaw]
    · exact .impI (distance_congr (congrInst2 f (add_zero t) (.eqRefl x)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (GaussianRationalDistanceOrder.distance_radius_mono_same (unit_positive (t+zero)) (zero_le _)
          (GaussianRationalPowerDifference.distance_refl_zero (inst2 f t x) (unit (t+zero)) (unit_positive (t+zero)))))
    · refine .impI ?_
      let j : PTm (k+1) := var 0
      let Δj := lt j (sh steps) :: pathLaw f (sh x) (sh t) (sh steps) (sh C) j :: Δ
      exact geometric_step _ _ _ (sh C) (sh t) j
        (path_step_at f _ _ _ _ j hs.wk.wk (Prf.hyp0 : Δj ⊢[PRAAx] _))
        (.impE (Prf.hyp1 : Δj ⊢[PRAAx] _) (le_trans (le_succ_self j) (Prf.hyp0 : Δj ⊢[PRAAx] _)))
  exact .impE (show Γ ⊢[PRAAx] pathLaw f x t steps C steps by
    simpa only [subst_pathLaw, sh, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE steps) (le_refl steps)

/-- Collapsing the finite `pred (unit steps)` factor gives twice the first
shell budget at the initial dyadic denominator. -/
theorem geometric_path_bound_coarse (f : PTm 2) (x t steps C : PTm k)
    (h : Γ ⊢[PRAAx] geometricPathRows f x t steps C) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f (t+steps) x) (inst2 f t x) (two*C) (unit t) :=
  distance_radius_mono _ _ _ _ (two*C) (unit t) (unit_positive (t+steps)) (unit_positive t)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] two*C*unit t*unit steps ≐ (two*C)*(unit t*unit steps)).eqTrans
        (congrMul (.eqRefl _) (pw_add two t steps).eqSymm))
      (mul_le_mul_left (two*C*unit t)
        (le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive steps)).eqSymm (le_succ_self _))))
    (geometric_path_bound f x t steps C h)

private def atMultiple (q M x : PTm k) : PTm k := GaussianRationalFiniteSum.sum ComplexQuarticEvaluator.body (q*M) x

ipra_subst atMultiple [GaussianRationalFiniteSum.subst_sum]

private theorem atMultiple_congr (q x : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx]
    atMultiple q A x ≐ atMultiple q B x :=
  GaussianRationalFiniteSum.sum_index_congr _ (congrMul (.eqRefl _) h) (.eqRefl _)

private theorem clipped_step (M t K p m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*dyadic t)) (hP : Γ ⊢[PRAAx] le (two*t) p) :
    let q := qchP m
    let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (atMultiple q (clipped M (succ t)) x) (atMultiple q (clipped M t) x) (cost m R) (unit t) := by
  dsimp only
  let q := qchP m
  let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
  have hU := unit_positive (Γ := Γ) t
  have hAdvance := dyadic_monotone (Γ := Γ) (le_succ_self t)
  refine (le_total M (dyadic t)).orE ?_ ?_
  · exact distance_congr
      (atMultiple_congr q x (clipped_terminal M (succ t) (le_trans Prf.hyp0 hAdvance.wk))).eqSymm
      (atMultiple_congr q x (clipped_terminal M t Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ (cost m R) (unit t) hU.wk hU.wk
        (le_congr (by ipra_ring) (.eqRefl _) (zero_le _))
        (GaussianRationalPowerDifference.distance_refl_zero (Γ := le M (dyadic t) :: Γ) (atMultiple q M x) (unit t) hU.wk))
  · let Δ := le (dyadic t) M :: Γ
    let J := dyadic t
    let B := clipped M (succ t)
    let L := monus B J
    have hM : Δ ⊢[PRAAx] le J M := Prf.hyp0
    have hLen : Δ ⊢[PRAAx] le (q*L) ((num 3*q)*unit (two*t)) :=
      le_congr (.eqRefl _) (by change Δ ⊢[PRAAx] q*(num 3*J) ≐ (num 3*q)*J; ipra_ring)
        (mul_le_mul_left q (clipped_step_room M t hM))
    have ht : Δ ⊢[PRAAx] le J (q*J) := le_congr (one_mul J) (.eqRefl _)
      (mul_le_mul_right J (le_congr (.eqRefl _) (prime_eq_succ_pred hp.wk).eqSymm (Common.one_le_succ _)))
    have cut : Δ ⊢[PRAAx] q*J+q*L ≐ q*B := (by ipra_ring : Δ ⊢[PRAAx] q*J+q*L ≐ q*(J+L)).eqTrans
      (congrMul (.eqRefl _) (eq_add_of_le (clipped_lower M (succ t) J hM hAdvance.wk)).eqSymm)
    exact distance_congr (GaussianRationalFiniteSum.sum_index_congr ComplexQuarticEvaluator.body cut (.eqRefl x))
      (atMultiple_congr q x (clipped_clock M t hM)).eqSymm (.eqRefl _) (.eqRefl _)
      (ComplexQuarticShellTail.aligned_window_dyadic J L K p m a b tpos tneg den R t (num 3*q)
        hp.wk hb.wk hab.wk hd.wk hR.wk hRs.wk ht hLen hP.wk)

private def clippedAtBody : PTm 2 :=
  atMultiple (fstT (var 1)) (clipped (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

private theorem clipped_at_body (q M x t : PTm k) :
    Γ ⊢[PRAAx] inst2 clippedAtBody t (pairT q (pairT M x)) ≐ atMultiple q (clipped M t) x := by
  simp only [inst2, clippedAtBody, subst_atMultiple, subst_clipped, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hM : Γ ⊢[PRAAx] fstT (sndT (pairT q (pairT M x))) ≐ M :=
    (congrFst (snd_pair q (pairT M x))).eqTrans (fst_pair M x)
  have hC : Γ ⊢[PRAAx] clipped (fstT (sndT (pairT q (pairT M x)))) t ≐ clipped M t := by
    ipra_congr (clipped (var 0) (var 1) : PTm 2) with [hM, .eqRefl t]
  exact GaussianRationalFiniteSum.sum_index_congr ComplexQuarticEvaluator.body
    (congrMul (fst_pair q (pairT M x)) hC)
    ((congrSnd (snd_pair q (pairT M x))).eqTrans (snd_pair M x))

/-- A finite tail of the literal evaluator from `q·2^(2t)` to any aligned
endpoint `qM` reached by shell `s` is at most twice the first shell budget.
The fixed phase precision covers all shells through `t+s`, and the root precision is arbitrary. -/
theorem aligned_finite_tail (M t s K p m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*unit (two*t)))
    (hStart : Γ ⊢[PRAAx] le (unit (two*t)) M) (hEnd : Γ ⊢[PRAAx] le M (unit (two*(t+s))))
    (hP : Γ ⊢[PRAAx] le (two*(t+s)) p) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue (qchP m*M) K p m a b tpos tneg den)
      (finiteValue (qchP m*unit (two*t)) K p m a b tpos tneg den) (two*cost m R) (unit t) := by
  let q := qchP m
  let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
  let C := cost m R
  have shells : Γ ⊢[PRAAx] geometricPathRows clippedAtBody (pairT q (pairT M x)) t s C := by
    refine .allI (.impI ?_)
    let Δ := Γ.map Fm.shift
    let sh (v : PTm k) := Syn.shift v
    let j : PTm (k+1) := var 0
    let Δj := lt j (sh s) :: Δ
    have hp' := AnalyticNumberTheory.Fermat.prime_shift hp; rw [qch_shift_P] at hp'
    have hRs' : Δ ⊢[PRAAx] le (sh R) (qchP (sh m)*dyadic (sh t)) := by
      simpa [Δ, sh, Fm.shift, Syn.shift, dyadic, qchP, two] using hRs.shift
    have hP' : Δ ⊢[PRAAx] le (two*(sh t+sh s)) (sh p) := by simpa [Δ, sh, Fm.shift, Syn.shift] using hP.shift
    have step := clipped_step (sh M) (sh t+j) (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)
      hp'.wk (Order.shift_one_le hb).wk (by simpa [Δ, sh, Fm.shift, Syn.shift] using hab.shift : Δ ⊢[PRAAx] _).wk
      (Order.shift_one_le hd).wk (by simpa [Δ, sh, Fm.shift, Syn.shift] using hR.shift : Δ ⊢[PRAAx] _).wk
      (le_trans hRs'.wk (mul_le_mul_left (qchP (sh m)) (dyadic_monotone (le_add_right (sh t) j))))
      (le_trans (mul_le_mul_left two (add_le_add_left (sh t) (le_of_lt (Prf.hyp0 : Δj ⊢[PRAAx] _)))) hP'.wk)
    let sx := ComplexQuarticEvaluator.data (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    have next := atMultiple_congr (qchP (sh m)) sx (by
      ipra_congr (clipped (var 0) (var 1) : PTm 2) with [.eqRefl _, (add_succ (sh t) j).eqSymm] :
        Δj ⊢[PRAAx] clipped (sh M) (succ (sh t+j)) ≐ clipped (sh M) (sh t+succ j))
    rw [show Syn.shift (pairT q (pairT M x)) = pairT (qchP (sh m)) (pairT (sh M) sx) by
          rw [show Syn.shift (pairT q (pairT M x)) = pairT (Syn.shift q) (pairT (Syn.shift M) (Syn.shift x)) by
            simp only [Syn.shift, subst_pairT], qch_shift_P m, ComplexQuarticEvaluator.shift_data],
        show Syn.shift C = cost (sh m) (sh R) by simp only [C, sh, Syn.shift, subst_cost]]
    exact distance_congr (next.eqTrans (clipped_at_body (qchP (sh m)) (sh M) sx (sh t+succ j)).eqSymm)
      (clipped_at_body (qchP (sh m)) (sh M) sx (sh t+j)).eqSymm (.eqRefl _) (.eqRefl _) step
  exact distance_congr ((clipped_at_body q M x (t+s)).eqTrans (atMultiple_congr q x (clipped_terminal M (t+s) hEnd)))
    ((clipped_at_body q M x t).eqTrans (atMultiple_congr q x (clipped_clock M t hStart))) (.eqRefl _) (.eqRefl _)
    (geometric_path_bound_coarse clippedAtBody (pairT q (pairT M x)) t s C shells)

/-- A primitive-recursive precision suffices for every aligned finite endpoint beyond the starting cutoff. -/
theorem aligned_terminal_clock (M t K m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*unit (two*t))) (hStart : Γ ⊢[PRAAx] le (unit (two*t)) M) :
    let p := two*(t+M)
    Γ ⊢[PRAAx] distanceBounded (finiteValue (qchP m*M) K p m a b tpos tneg den)
      (finiteValue (qchP m*unit (two*t)) K p m a b tpos tneg den) (two*cost m R) (unit t) :=
  aligned_finite_tail M t M K _ m a b tpos tneg den R hp hb hab hd hR hRs hStart
    (le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow M))
      (GaussianExponentialReference.unit_monotone
        (le_trans (le_add_left M t) (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (t+M) (t+M)))))) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticDyadicTail
