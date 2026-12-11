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
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMonicReduction (evaluate_congr)
open CyclotomicExactDivides (cyclotomicExact)
open CoprimeStagesLists (mul plus nil unit mul_value plus_value nil_value unit_value subst_nil subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep)
open CoprimeStagesPairwise (pairA pairB pair_bezout)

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
  simpa only [bez, bezF, bezInitial, subst_pairT, subst_nil, subst_unit] using
    rec2_zero (Γ := Γ) bezInitial bezBody (pairT k D)

theorem step_program (k D j S : PTm n) : Γ ⊢[PRAAx] app bezStepF ![k, D, j, S] ≐ bezStep k D j S := by
  simpa [bezStepF] using toPR_eq (Γ := Γ) (bezStep (var 0) (var 1) (var 2) (var 3) : PTm 4) ![k, D, j, S]

theorem bez_succ (k D j : PTm n) : Γ ⊢[PRAAx] bez k D (succ j) ≐ bezStep k D j (bez k D j) := by
  refine (rec2_succ_app bezInitial bezStepF ![fstT (var 2), sndT (var 2), var 0, var 1] j (pairT k D) _
    (by funext i; fin_cases i <;> simp; rfl)).eqTrans
      ((step_program (fstT (pairT k D)) (sndT (pairT k D)) j (bez k D j)).eqTrans ?_)
  ipra_congr (bezStep (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair k D, snd_pair k D, Prf.eqRefl j, Prf.eqRefl (bez k D j)]

/-! ### The invariant -/

def bezLaw (k D z j : PTm n) : Fm PTm n :=
  le j (succ D) ⟶ qadd (qmul (evaluate (fstT (bez k D j)) z) (evaluate (phi (succ D)) z))
    (qmul (evaluate (sndT (bez k D j)) z) (evaluate (gauss (succ k) j) z)) ≐ qone

ipra_subst bezLaw

theorem bez_base (k D z : PTm n) : Γ ⊢[PRAAx] bezLaw k D z zero := by
  refine .impI ?_
  ipra_gauss_eq with [
    (evaluate_congr ((congrFst (bez_zero k D)).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans (nil_value z),
    (evaluate_congr ((congrSnd (bez_zero k D)).eqTrans (snd_pair _ _)) (.eqRefl z)).eqTrans (unit_value z),
    (evaluate_congr (gauss_zero (succ k)) (.eqRefl z)).eqTrans (unit_value z)]

private theorem phi_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] phi a ≐ phi b := by
  ipra_congr (phi (var 0) : PTm 1) with [h]

theorem bez_step (k D z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (ih : Γ ⊢[PRAAx] bezLaw k D z j) : Γ ⊢[PRAAx] bezLaw k D z (succ j) := by
  unfold bezLaw
  ipra_enter [hle] with [hExact, ih]
  let m := succ k
  have prev := Prf.impE ih (le_trans (le_succ_self _) hle)
  ipra_cases zero_or_succ j as [hj, hjs] with [hExact, prev, hle]
  · have keep := (bez_succ k D j).eqTrans (RationalArithmetic.select_zero _ _ _
      ((Common.congrSg hj).eqTrans Signum.sg_zero))
    exact (GaussianRationalSyntheticDivision.qadd_congr
      (GaussianRationalSyntheticDivision.qmul_congr (evaluate_congr (congrFst keep) (.eqRefl z)) (.eqRefl _))
      (GaussianRationalSyntheticDivision.qmul_congr (evaluate_congr (congrSnd keep) (.eqRefl z))
        (evaluate_congr (gauss_skip m j hj) (.eqRefl z)))).eqTrans prev
  · have bit := (Common.congrSg hjs).eqTrans (Signum.sg_succ _)
    ipra_cases zero_or_succ (rem m j) as [hrem, hrem] with [hExact, prev, hle, hjs, bit]
    · -- `j ∣ m`: the Bezout product with the pair `(Φ_d, Φ_j)`
      have take := (bez_succ k D j).eqTrans ((RationalArithmetic.select_one _ _ _ bit).eqTrans
        (RationalArithmetic.select_zero _ _ _ ((Common.congrSg hrem).eqTrans Signum.sg_zero)))
      have pair := pair_bezout D (pred j) z hExact (le_congr (congrSucc hjs) (.eqRefl _) hle)
      have pair' := (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
        (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
          (evaluate_congr (phi_congr hjs.eqSymm) (.eqRefl z)).eqSymm)).eqTrans pair
      have vU := (evaluate_congr ((congrFst take).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans
        ((plus_value _ _ z).eqTrans (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
          ((mul_value _ _ z).eqTrans (GaussianRationalSyntheticDivision.qmul_congr (mul_value _ _ z) (.eqRefl _)))))
      have vV := (evaluate_congr ((congrSnd take).eqTrans (snd_pair _ _)) (.eqRefl z)).eqTrans (mul_value _ _ z)
      have vG := (evaluate_congr (gauss_take m j hjs hrem) (.eqRefl z)).eqTrans (mul_value _ _ z)
      exact (GaussianRationalSyntheticDivision.qadd_congr (GaussianRationalSyntheticDivision.qmul_congr vU (.eqRefl _))
        (GaussianRationalSyntheticDivision.qmul_congr vV vG)).eqTrans (CoprimeStagesLists.bezout_product prev pair')
    · have keep := (bez_succ k D j).eqTrans ((RationalArithmetic.select_one _ _ _ bit).eqTrans
        (RationalArithmetic.select_one _ _ _ ((Common.congrSg hrem).eqTrans (Signum.sg_succ _))))
      exact (GaussianRationalSyntheticDivision.qadd_congr
        (GaussianRationalSyntheticDivision.qmul_congr (evaluate_congr (congrFst keep) (.eqRefl z)) (.eqRefl _))
        (GaussianRationalSyntheticDivision.qmul_congr (evaluate_congr (congrSnd keep) (.eqRefl z))
          (evaluate_congr (gauss_keep m j hjs hrem) (.eqRefl z)))).eqTrans prev

/-- **The Bezout identity of `Φ_d` and the stages**, at every `j ≤ d`. -/
theorem bez_law (k D z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D)) :
    Γ ⊢[PRAAx] bezLaw k D z j := by
  ipra_induct j (⟨le_QF _ _, trivial⟩) using [subst_bezLaw]
  · exact bez_base k D z
  · ipra_step [ih] with [hExact] using [CyclotomicExactDivides.subst_cyclotomicExact,
      ConciseIPRA.PTm.subst_succ]
    exact bez_step (Syn.shift k) (Syn.shift D) (Syn.shift z) (var 0) hExact ih

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesFold
