import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesPairwise

/-!
# `Φ_d` is coprime to the stage `S_d = ∏_{e ∣ m, e < d} Φ_e`

Notation: `m = k+1`, `d = D+1 ≤ k`, `Φ_e = phi e`, `[A](z)` the value of a Gaussian list at `z`,
`gauss m j = ∏_{1 ≤ e < j, e ∣ m} Φ_e` (`CoprimeStagesProducts`). The pair of Bezout lists
`bez k D j = (U_j, V_j)` is computed along the divisors of `m`:

* `U_0 = 0`, `V_0 = 1`;
* at a divisor `1 ≤ j` of `m`: `U_(j+1) = U_j + (V_j·gauss m j)·pairA D (j−1)`,
  `V_(j+1) = V_j·pairB D (j−1)` (the pairwise lists of `CoprimeStagesPairwise`); otherwise unchanged.

Proved, for arbitrary terms:

* `bez_law`: **if every division at `m' ≤ d` is exact (`cyclotomicExact d`), then for every
  `j ≤ d`, `U_j·Φ_d + V_j·gauss m j = 1` at every point** (bounded induction on `j`; the step is
  `CoprimeStagesLists.bezout_product` with `pairA·Φ_d + pairB·Φ_j = 1`).

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qone_canonical qzero_add)
open GaussianRationalMonicReduction (evaluate_congr)
open CyclotomicExactDivides (cyclotomicExact)
open CoprimeStagesLists (mul plus nil unit mul_value plus_value nil_value unit_value bezout_product
  subst_mul subst_plus subst_nil subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep subst_phi subst_gauss)
open CoprimeStagesPairwise (pairA pairB pair_bezout subst_pairA subst_pairB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The fold of Bezout pairs -/

/-- One step of the fold at index `j`, on the pair `S = (U, V)`. -/
def bezStep (k D j S : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg j) S
    (RationalArithmetic.select (Signum.sg (rem (succ k) j))
      (pairT (plus (fstT S) (mul (mul (sndT S) (gauss (succ k) j)) (pairA D (pred j))))
        (mul (sndT S) (pairB D (pred j)))) S)

ipra_subst bezStep [Signum.sg]

def bezStepF : PR 4 := PTm.toPR (bezStep (var 0) (var 1) (var 2) (var 3))
def bezInitial : PTm 1 := pairT nil unit
def bezBody : PTm 3 := app bezStepF ![fstT (var 2), sndT (var 2), var 0, var 1]
def bezF : PR 2 := rec2 bezInitial bezBody

/-- The pair `(U_j, V_j)`. -/
def bez (k D j : PTm n) : PTm n := ap2 bezF j (pairT k D)

ipra_subst bez

theorem bez_zero (k D : PTm n) : Γ ⊢[PRAAx] bez k D zero ≐ pairT nil unit := by
  have e := rec2_zero (Γ := Γ) bezInitial bezBody (pairT k D)
  simp only [bezInitial, subst_pairT, subst_nil, subst_unit] at e
  exact e

theorem step_program (k D j S : PTm n) : Γ ⊢[PRAAx] app bezStepF ![k, D, j, S] ≐ bezStep k D j S := by
  simpa [bezStepF] using toPR_eq (Γ := Γ) (bezStep (var 0) (var 1) (var 2) (var 3) : PTm 4) ![k, D, j, S]

theorem bez_succ (k D j : PTm n) : Γ ⊢[PRAAx] bez k D (succ j) ≐ bezStep k D j (bez k D j) := by
  have e : Γ ⊢[PRAAx] bez k D (succ j) ≐
      app bezStepF ![fstT (pairT k D), sndT (pairT k D), j, bez k D j] :=
    rec2_succ_app bezInitial bezStepF ![fstT (var 2), sndT (var 2), var 0, var 1] j (pairT k D) _
      (by funext i; fin_cases i <;> simp <;> rfl)
  refine e.eqTrans ((step_program _ _ _ _).eqTrans ?_)
  ipra_congr (bezStep (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair k D, snd_pair k D, Prf.eqRefl j, Prf.eqRefl (bez k D j)]

/-! ### The invariant -/

def bezLaw (k D z j : PTm n) : Fm PTm n :=
  le j (succ D) ⟶ qadd (qmul (evaluate (fstT (bez k D j)) z) (evaluate (phi (succ D)) z))
    (qmul (evaluate (sndT (bez k D j)) z) (evaluate (gauss (succ k) j) z)) ≐ qone

ipra_subst bezLaw

theorem bez_base (k D z : PTm n) : Γ ⊢[PRAAx] bezLaw k D z zero := by
  refine .impI ?_
  have vU : le zero (succ D) :: Γ ⊢[PRAAx] evaluate (fstT (bez k D zero)) z ≐ qzero :=
    (evaluate_congr ((congrFst (bez_zero k D)).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans (nil_value z)
  have vV : le zero (succ D) :: Γ ⊢[PRAAx] evaluate (sndT (bez k D zero)) z ≐ qone :=
    (evaluate_congr ((congrSnd (bez_zero k D)).eqTrans (snd_pair _ _)) (.eqRefl z)).eqTrans (unit_value z)
  have vG : le zero (succ D) :: Γ ⊢[PRAAx] evaluate (gauss (succ k) zero) z ≐ qone :=
    (evaluate_congr (gauss_zero _) (.eqRefl z)).eqTrans (unit_value z)
  exact (qadd_congr ((qmul_congr vU (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _))
    ((qmul_congr vV vG).eqTrans (GaussianReciprocalHorner.qmul_one_right qone qone_canonical))).eqTrans
      (qzero_add _ qone_canonical)

theorem bez_step (k D z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (ih : Γ ⊢[PRAAx] bezLaw k D z j) : Γ ⊢[PRAAx] bezLaw k D z (succ j) := by
  refine .impI ?_
  let m := succ k
  let B := bez k D j
  let f := evaluate (phi (succ D)) z
  let Δ := le (succ j) (succ D) :: Γ
  have below : Δ ⊢[PRAAx] le j (succ D) := le_trans (le_succ_self _) Prf.hyp0
  have prev : Δ ⊢[PRAAx] qadd (qmul (evaluate (fstT B) z) f)
      (qmul (evaluate (sndT B) z) (evaluate (gauss m j) z)) ≐ qone := Prf.impE ih.wk below
  refine .orE (zero_or_succ j) ?_ ?_
  · let Θ := (j ≐ zero) :: Δ
    have keep : Θ ⊢[PRAAx] bez k D (succ j) ≐ B :=
      (bez_succ k D j).eqTrans (RationalArithmetic.select_zero _ _ _
        ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero))
    exact (qadd_congr (qmul_congr (evaluate_congr (congrFst keep) (.eqRefl z)) (.eqRefl _))
      (qmul_congr (evaluate_congr (congrSnd keep) (.eqRefl z))
        (evaluate_congr (gauss_skip m j Prf.hyp0) (.eqRefl z)))).eqTrans prev.wk
  · let Θ := (j ≐ succ (pred j)) :: Δ
    have hjs : Θ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have bit : Θ ⊢[PRAAx] Signum.sg j ≐ one := (Common.congrSg hjs).eqTrans (Signum.sg_succ _)
    refine .orE (zero_or_succ (rem m j)) ?_ ?_
    · -- `j ∣ m`: the Bezout product with the pair `(Φ_d, Φ_j)`
      let Λ := (rem m j ≐ zero) :: Θ
      have hrem : Λ ⊢[PRAAx] rem m j ≐ zero := Prf.hyp0
      let U' := plus (fstT B) (mul (mul (sndT B) (gauss m j)) (pairA D (pred j)))
      let V' := mul (sndT B) (pairB D (pred j))
      have take : Λ ⊢[PRAAx] bez k D (succ j) ≐ pairT U' V' :=
        (bez_succ k D j).eqTrans ((RationalArithmetic.select_one _ _ _ bit.wk).eqTrans
          (RationalArithmetic.select_zero _ _ _ ((Common.congrSg hrem).eqTrans Signum.sg_zero)))
      have hlt : Λ ⊢[PRAAx] lt (succ (pred j)) (succ D) :=
        le_congr (congrSucc hjs.wk) (.eqRefl _) (Prf.hyp2 : Λ ⊢[PRAAx] le (succ j) (succ D))
      have hΦ : Λ ⊢[PRAAx] evaluate (phi (succ (pred j))) z ≐ evaluate (phi j) z := by
        refine evaluate_congr ?_ (.eqRefl z)
        ipra_congr (phi (var 0) : PTm 1) with [hjs.wk.eqSymm]
      have pair := pair_bezout D (pred j) z hExact.wk.wk.wk hlt
      have pair' : Λ ⊢[PRAAx] qadd (qmul (evaluate (pairA D (pred j)) z) f)
          (qmul (evaluate (pairB D (pred j)) z) (evaluate (phi j) z)) ≐ qone :=
        (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) hΦ.eqSymm)).eqTrans pair
      have prod := bezout_product prev.wk.wk pair'
      have vU : Λ ⊢[PRAAx] evaluate (fstT (bez k D (succ j))) z ≐
          qadd (evaluate (fstT B) z) (qmul (qmul (evaluate (sndT B) z) (evaluate (gauss m j) z))
            (evaluate (pairA D (pred j)) z)) :=
        (evaluate_congr ((congrFst take).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans
          ((plus_value _ _ z).eqTrans (qadd_congr (.eqRefl _) ((mul_value _ _ z).eqTrans
            (qmul_congr (mul_value _ _ z) (.eqRefl _)))))
      have vV : Λ ⊢[PRAAx] evaluate (sndT (bez k D (succ j))) z ≐
          qmul (evaluate (sndT B) z) (evaluate (pairB D (pred j)) z) :=
        (evaluate_congr ((congrSnd take).eqTrans (snd_pair _ _)) (.eqRefl z)).eqTrans (mul_value _ _ z)
      have vG : Λ ⊢[PRAAx] evaluate (gauss m (succ j)) z ≐
          qmul (evaluate (gauss m j) z) (evaluate (phi j) z) :=
        (evaluate_congr (gauss_take m j hjs.wk hrem) (.eqRefl z)).eqTrans (mul_value _ _ z)
      exact (qadd_congr (qmul_congr vU (.eqRefl _)) (qmul_congr vV vG)).eqTrans prod
    · let Λ := (rem m j ≐ succ (pred (rem m j))) :: Θ
      have hrem : Λ ⊢[PRAAx] rem m j ≐ succ (pred (rem m j)) := Prf.hyp0
      have keep : Λ ⊢[PRAAx] bez k D (succ j) ≐ B :=
        (bez_succ k D j).eqTrans ((RationalArithmetic.select_one _ _ _ bit.wk).eqTrans
          (RationalArithmetic.select_one _ _ _ ((Common.congrSg hrem).eqTrans (Signum.sg_succ _))))
      exact (qadd_congr (qmul_congr (evaluate_congr (congrFst keep) (.eqRefl z)) (.eqRefl _))
        (qmul_congr (evaluate_congr (congrSnd keep) (.eqRefl z))
          (evaluate_congr (gauss_keep m j hjs.wk hrem) (.eqRefl z)))).eqTrans prev.wk.wk

/-- **The Bezout identity of `Φ_d` and the stages**, at every `j ≤ d`. -/
theorem bez_law (k D z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D)) :
    Γ ⊢[PRAAx] bezLaw k D z j := by
  have te : Γ.map Fm.shift ⊢[PRAAx] cyclotomicExact (succ (Syn.shift D)) := by
    simpa only [Fm.shift, CyclotomicExactDivides.subst_cyclotomicExact, Syn.shift,
      ConciseIPRA.PTm.subst_succ] using hExact.shift
  have all : Γ ⊢[PRAAx] .all (bezLaw (Syn.shift k) (Syn.shift D) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_bezLaw]
    · exact bez_base k D z
    · exact bez_step (Γ := bezLaw (Syn.shift k) (Syn.shift D) (Syn.shift z) (var 0) :: Γ.map Fm.shift)
        (Syn.shift k) (Syn.shift D) (Syn.shift z) (var 0) te.wk Prf.hyp0
  ipra_simpa_inst [subst_bezLaw] using all.allE j

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesFold
