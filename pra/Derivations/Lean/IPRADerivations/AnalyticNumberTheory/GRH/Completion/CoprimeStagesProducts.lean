import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesSpread

/-!
# Gaussian divisor products and the values of the computed stages

Notation: `Φ_e = phi e` is the monic Gaussian list of the computed `cyclotomicList e`;
`[A](z)` is the value of a Gaussian list at `z`. `gauss a j` is the Gaussian product
`∏_{1 ≤ e < j, e ∣ a} Φ_e`, computed with the unconditional product `CoprimeStagesLists.mul`
(recursion `gauss a 0 = 1`, `gauss a (j+1) = gauss a j · Φ_j` if `1 ≤ j`, `j ∣ a`, else unchanged).
`divisorStage (table N) (N+1) j` is the rational stage of the cyclotomic program at `m = N+1`.

Proved, for arbitrary terms:

* `stage_value`: if every division at `m' ≤ N` is exact (`cyclotomicExact N`), then for `j ≤ N+1`
  the rational stage `divisorStage (table N) (N+1) j` has leading coefficient one and its monic
  list has the values of `gauss (N+1) j` (bounded induction on `j`);
* `divisor_value`: in particular `[P_(N+1)](z) = [gauss (N+1) (N+1)](z)`;
* `binomial_split`: **from `cyclotomicExact (k+1)`, `z^(k+1) − 1 = [Φ_(k+1)](z)·[gauss (k+1) (k+1)](z)`
  at every point**;
* `exact_mono`: `cyclotomicExact N` gives `cyclotomicExact N'` for `N' ≤ N`.

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesProducts

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup singleton_evaluation
  evaluate_congr)
open RationalGaussianEmbedding (embed scalarOne)
open RationalPolynomialProductGaussianEmbedding (product)
open CyclotomicProgramDivisorProduct (divisorStage stage_zero stage_succ)
open CyclotomicProgramTable (table cyclotomicList table_entry table_good)
open CyclotomicExactDivides (exactAt cyclotomicExact divisorMonic divisorDegree exact_at_of)
open CyclotomicCompositeValues (degreeOf monicOf productOf product_lead product_value phi_lead
  phi_positive phi_degree_positive monic_value)
open CyclotomicCompositeDivides (lead_congr unit_embedded)
open CoprimeStagesLists (mul unit mul_value unit_value subst_mul subst_unit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The Gaussian divisor product -/

/-- `Φ_e`, the monic Gaussian list of the computed `cyclotomicList e`. -/
def phi (e : PTm n) : PTm n := monicOf (cyclotomicList e)

ipra_subst phi

/-- Multiply by `Φ_e` when `1 ≤ e` and `e ∣ a`. -/
def gaussStep (a e A : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg e) A
    (RationalArithmetic.select (Signum.sg (rem a e)) (mul A (phi e)) A)

ipra_subst gaussStep [Signum.sg]

def gaussStepF : PR 3 := PTm.toPR (gaussStep (var 0) (var 1) (var 2))
def gaussInitial : PTm 1 := unit
def gaussBody : PTm 3 := app gaussStepF ![var 2, var 0, var 1]
def gaussF : PR 2 := rec2 gaussInitial gaussBody

/-- `∏_{1 ≤ e < j, e ∣ a} Φ_e`. -/
def gauss (a j : PTm n) : PTm n := ap2 gaussF j a

ipra_subst gauss

theorem gauss_zero (a : PTm n) : Γ ⊢[PRAAx] gauss a zero ≐ unit := by
  have e := rec2_zero (Γ := Γ) gaussInitial gaussBody a
  simp only [gaussInitial, subst_unit] at e
  exact e

theorem step_program (a e A : PTm n) : Γ ⊢[PRAAx] app gaussStepF ![a, e, A] ≐ gaussStep a e A := by
  simpa [gaussStepF] using toPR_eq (Γ := Γ) (gaussStep (var 0) (var 1) (var 2) : PTm 3) ![a, e, A]

theorem gauss_succ (a j : PTm n) : Γ ⊢[PRAAx] gauss a (succ j) ≐ gaussStep a j (gauss a j) := by
  have e : Γ ⊢[PRAAx] gauss a (succ j) ≐ app gaussStepF ![a, j, gauss a j] :=
    rec2_succ_app gaussInitial gaussStepF ![var 2, var 0, var 1] j a _
      (by funext i; fin_cases i <;> simp <;> rfl)
  exact e.eqTrans (step_program _ _ _)

theorem gauss_skip (a j : PTm n) (h : Γ ⊢[PRAAx] j ≐ zero) : Γ ⊢[PRAAx] gauss a (succ j) ≐ gauss a j :=
  (gauss_succ a j).eqTrans (RationalArithmetic.select_zero _ _ _ ((Common.congrSg h).eqTrans Signum.sg_zero))

theorem gauss_take (a j : PTm n) (hj : Γ ⊢[PRAAx] j ≐ succ (pred j)) (hr : Γ ⊢[PRAAx] rem a j ≐ zero) :
    Γ ⊢[PRAAx] gauss a (succ j) ≐ mul (gauss a j) (phi j) :=
  (gauss_succ a j).eqTrans ((RationalArithmetic.select_one _ _ _ ((Common.congrSg hj).eqTrans (Signum.sg_succ _))).eqTrans
    (RationalArithmetic.select_zero _ _ _ ((Common.congrSg hr).eqTrans Signum.sg_zero)))

theorem gauss_keep (a j : PTm n) (hj : Γ ⊢[PRAAx] j ≐ succ (pred j))
    (hr : Γ ⊢[PRAAx] rem a j ≐ succ (pred (rem a j))) : Γ ⊢[PRAAx] gauss a (succ j) ≐ gauss a j :=
  (gauss_succ a j).eqTrans ((RationalArithmetic.select_one _ _ _ ((Common.congrSg hj).eqTrans (Signum.sg_succ _))).eqTrans
    (RationalArithmetic.select_one _ _ _ ((Common.congrSg hr).eqTrans (Signum.sg_succ _))))

/-! ### Exactness below -/

theorem exact_mono (N N' : PTm n) (h : Γ ⊢[PRAAx] cyclotomicExact N) (hle : Γ ⊢[PRAAx] le N' N) :
    Γ ⊢[PRAAx] cyclotomicExact N' := by
  unfold cyclotomicExact
  ipra_enter [hi] with [h, hle]
  exact exact_at_of _ _ h (le_trans hi hle)

/-! ### The rational stages and the Gaussian products -/

/-- The fold invariant: leading one, and the values of `gauss`. -/
def stageLaw (N z j : PTm n) : Fm PTm n :=
  le j (succ N) ⟶ (embed (entry (divisorStage (table N) (succ N) j) zero) ≐ qone) ⋏
    (evaluate (monicOf (divisorStage (table N) (succ N) j)) z ≐ evaluate (gauss (succ N) j) z)

ipra_subst stageLaw

theorem stage_base (N z : PTm n) : Γ ⊢[PRAAx] stageLaw N z zero := by
  refine .impI (.andI ?_ ?_)
  · exact (RationalGaussianEmbedding.embed_congr ((entry_congr (stage_zero _ _) (.eqRefl _)).eqTrans
      (singleton_lookup _))).eqTrans RationalGaussianEmbedding.embed_one
  · let S := divisorStage (table N) (succ N) zero
    have hS1 : le zero (succ N) :: Γ ⊢[PRAAx] length S ≐ one :=
      (congrFst (stage_zero _ _)).eqTrans (singleton_length _)
    have hS : le zero (succ N) :: Γ ⊢[PRAAx] length S ≐ succ (pred (length S)) :=
      hS1.eqTrans (congrSucc ((congrPred hS1).eqTrans (pred_succ _)).eqSymm)
    have leadS : le zero (succ N) :: Γ ⊢[PRAAx] embed (entry S zero) ≐ qone :=
      (RationalGaussianEmbedding.embed_congr ((entry_congr (stage_zero _ _) (.eqRefl _)).eqTrans
        (singleton_lookup _))).eqTrans RationalGaussianEmbedding.embed_one
    have vS : le zero (succ N) :: Γ ⊢[PRAAx] evaluate (monicOf S) z ≐ qone :=
      (monic_value S (singleton qone) z hS leadS ((singleton_length _).eqTrans hS1.eqSymm)
        (unit_embedded S hS1 leadS)).eqTrans
          ((singleton_evaluation qone z).eqTrans (GaussianTranslatedNonconstant.recode_eq _ qone_canonical))
    exact vS.eqTrans ((unit_value z).eqSymm.eqTrans (evaluate_congr (gauss_zero _) (.eqRefl z)).eqSymm)

theorem stage_step (N z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact N)
    (ih : Γ ⊢[PRAAx] stageLaw N z j) : Γ ⊢[PRAAx] stageLaw N z (succ j) := by
  refine .impI ?_
  let T := table N
  let a := succ N
  let Δ := le (succ j) a :: Γ
  have below : Δ ⊢[PRAAx] le j a := le_trans (le_succ_self _) Prf.hyp0
  have prev := Prf.impE ih.wk below
  have leadS : Δ ⊢[PRAAx] embed (entry (divisorStage T a j) zero) ≐ qone := prev.andE₁
  have valS : Δ ⊢[PRAAx] evaluate (monicOf (divisorStage T a j)) z ≐ evaluate (gauss a j) z := prev.andE₂
  have hjN : Δ ⊢[PRAAx] le j N := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  refine .orE (zero_or_succ j) ?_ ?_
  · let Θ := (j ≐ zero) :: Δ
    have keepS : Θ ⊢[PRAAx] divisorStage T a (succ j) ≐ divisorStage T a j :=
      (stage_succ _ _ _).eqTrans (RationalArithmetic.select_zero _ _ _
        ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero))
    have keepG : Θ ⊢[PRAAx] gauss a (succ j) ≐ gauss a j := gauss_skip a j Prf.hyp0
    exact .andI (lead_congr keepS.eqSymm leadS.wk)
      ((evaluate_congr (CyclotomicCompositeDivides.monic_congr keepS) (.eqRefl z)).eqTrans
        (valS.wk.eqTrans (evaluate_congr keepG.eqSymm (.eqRefl z))))
  · let Θ := (j ≐ succ (pred j)) :: Δ
    have hjs : Θ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    refine .orE (zero_or_succ (rem a j)) ?_ ?_
    · let Λ := (rem a j ≐ zero) :: Θ
      have hrem : Λ ⊢[PRAAx] rem a j ≐ zero := Prf.hyp0
      have hT : Λ ⊢[PRAAx] entry T j ≐ cyclotomicList j := table_entry N j hjN.wk.wk
      have hl : Λ ⊢[PRAAx] pred (length (entry T j)) ≐ pred (length (cyclotomicList j)) :=
        congrPred (congrFst hT)
      have prod : Λ ⊢[PRAAx] product (divisorStage T a j) (entry T j) (pred (length (divisorStage T a j)))
          (pred (length (entry T j))) ≐ product (divisorStage T a j) (cyclotomicList j)
            (pred (length (divisorStage T a j))) (pred (length (cyclotomicList j))) := by
        ipra_congr (product (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [Prf.eqRefl (divisorStage T a j), hT, Prf.eqRefl (pred (length (divisorStage T a j))), hl]
      have hstep : Λ ⊢[PRAAx] divisorStage T a (succ j) ≐ productOf (divisorStage T a j) (cyclotomicList j) :=
        (stage_succ _ _ _).eqTrans ((RationalArithmetic.select_one _ _ _
          ((Common.congrSg hjs.wk).eqTrans (Signum.sg_succ _))).eqTrans
            ((RationalArithmetic.select_zero _ _ _ ((Common.congrSg hrem).eqTrans Signum.sg_zero)).eqTrans prod))
      have below' : Λ ⊢[PRAAx] lt (pred j) N := le_congr hjs.wk (.eqRefl _) hjN.wk.wk
      have exactPrev : Λ ⊢[PRAAx] exactAt (pred j) := exact_at_of N (pred j) hExact.wk.wk.wk below'
      have hΦj : Λ ⊢[PRAAx] cyclotomicList (succ (pred j)) ≐ cyclotomicList j := by
        ipra_congr (cyclotomicList (var 0) : PTm 1) with [hjs.wk.eqSymm]
      have leadP : Λ ⊢[PRAAx] embed (entry (cyclotomicList j) zero) ≐ qone :=
        lead_congr hΦj (phi_lead (pred j) exactPrev)
      have hS : Λ ⊢[PRAAx] length (divisorStage T a j) ≐ succ (pred (length (divisorStage T a j))) :=
        Common.pos_of_one_le (CyclotomicProgramDivisorProduct.stage_good T a j (table_good N) below.wk.wk).andE₁
      have hP : Λ ⊢[PRAAx] length (cyclotomicList j) ≐ succ (pred (length (cyclotomicList j))) :=
        phi_positive j
      have takeG : Λ ⊢[PRAAx] gauss a (succ j) ≐ mul (gauss a j) (phi j) := gauss_take a j hjs.wk hrem
      refine .andI (lead_congr hstep.eqSymm (product_lead _ _ leadS.wk.wk leadP)) ?_
      exact (evaluate_congr (CyclotomicCompositeDivides.monic_congr hstep) (.eqRefl z)).eqTrans
        ((product_value _ _ z hS hP leadS.wk.wk leadP).eqTrans
          ((qmul_congr valS.wk.wk (.eqRefl _)).eqTrans
            ((mul_value _ _ z).eqSymm.eqTrans (evaluate_congr takeG.eqSymm (.eqRefl z)))))
    · let Λ := (rem a j ≐ succ (pred (rem a j))) :: Θ
      have hrem : Λ ⊢[PRAAx] rem a j ≐ succ (pred (rem a j)) := Prf.hyp0
      have keepS : Λ ⊢[PRAAx] divisorStage T a (succ j) ≐ divisorStage T a j :=
        (stage_succ _ _ _).eqTrans (CyclotomicFactorPrimeDivisor.step_keep _ _ _ _
          ((Common.congrSg hjs.wk).eqTrans (Signum.sg_succ _)) ((Common.congrSg hrem).eqTrans (Signum.sg_succ _)))
      have keepG : Λ ⊢[PRAAx] gauss a (succ j) ≐ gauss a j := gauss_keep a j hjs.wk hrem
      exact .andI (lead_congr keepS.eqSymm leadS.wk.wk)
        ((evaluate_congr (CyclotomicCompositeDivides.monic_congr keepS) (.eqRefl z)).eqTrans
          (valS.wk.wk.eqTrans (evaluate_congr keepG.eqSymm (.eqRefl z))))

theorem stage_law (N z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact N) : Γ ⊢[PRAAx] stageLaw N z j := by
  have te : Γ.map Fm.shift ⊢[PRAAx] cyclotomicExact (Syn.shift N) := by
    simpa only [Fm.shift, CyclotomicExactDivides.subst_cyclotomicExact, Syn.shift] using hExact.shift
  have all : Γ ⊢[PRAAx] .all (stageLaw (Syn.shift N) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial, trivial⟩) [subst_stageLaw]
    · exact stage_base N z
    · exact stage_step (Γ := stageLaw (Syn.shift N) (Syn.shift z) (var 0) :: Γ.map Fm.shift)
        (Syn.shift N) (Syn.shift z) (var 0) te.wk Prf.hyp0
  ipra_simpa_inst [subst_stageLaw] using all.allE j

/-- **The values of a stage.** -/
theorem stage_value (N z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact N) (hj : Γ ⊢[PRAAx] le j (succ N)) :
    Γ ⊢[PRAAx] evaluate (monicOf (divisorStage (table N) (succ N) j)) z ≐ evaluate (gauss (succ N) j) z :=
  (Prf.impE (stage_law N z j hExact) hj).andE₂

theorem stage_lead (N z j : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact N) (hj : Γ ⊢[PRAAx] le j (succ N)) :
    Γ ⊢[PRAAx] embed (entry (divisorStage (table N) (succ N) j) zero) ≐ qone :=
  (Prf.impE (stage_law N z j hExact) hj).andE₁

/-- **The value of the divisor product** `P_(N+1)`. -/
theorem divisor_value (N z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact N) :
    Γ ⊢[PRAAx] evaluate (divisorMonic N) z ≐ evaluate (gauss (succ N) (succ N)) z :=
  stage_value N z (succ N) hExact (le_refl _)

/-! ### `X^m − 1 = Φ_m · ∏_{e ∣ m, e < m} Φ_e` at every point -/

/-- **The binomial split at `m = k+1`.** -/
theorem binomial_split (k z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ k)) :
    Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐
      qmul (evaluate (phi (succ k)) z) (evaluate (gauss (succ k) (succ k)) z) := by
  have hk : Γ ⊢[PRAAx] exactAt k := exact_at_of (succ k) k hExact (le_refl _)
  have hbelow : Γ ⊢[PRAAx] cyclotomicExact k := exact_mono (succ k) k hExact (le_succ_self _)
  have pv : Γ ⊢[PRAAx] evaluate (divisorMonic k) z ≐ evaluate (gauss (succ k) (succ k)) z :=
    divisor_value k z hbelow
  refine .orE (zero_or_succ (divisorDegree k)) ?_ ?_
  · let Δ := (divisorDegree k ≐ zero) :: Γ
    let S := divisorStage (table k) (succ k) (succ k)
    have hpos : Δ ⊢[PRAAx] length S ≐ succ (pred (length S)) :=
      Common.pos_of_one_le (CyclotomicProgramDivisorProduct.stage_good (table k) (succ k) (succ k)
        (table_good k) (le_refl _)).andE₁
    have hS1 : Δ ⊢[PRAAx] length S ≐ one := hpos.eqTrans (congrSucc Prf.hyp0)
    have leadS : Δ ⊢[PRAAx] embed (entry S zero) ≐ qone := stage_lead k z (succ k) hbelow.wk (le_refl _)
    have vS : Δ ⊢[PRAAx] evaluate (monicOf S) z ≐ qone :=
      (monic_value S (singleton qone) z hpos leadS ((singleton_length _).eqTrans hS1.eqSymm)
        (unit_embedded S hS1 leadS)).eqTrans
          ((singleton_evaluation qone z).eqTrans (GaussianTranslatedNonconstant.recode_eq _ qone_canonical))
    have one' : Δ ⊢[PRAAx] evaluate (singleton qone) z ≐ evaluate (gauss (succ k) (succ k)) z :=
      ((singleton_evaluation qone z).eqTrans (GaussianTranslatedNonconstant.recode_eq _ qone_canonical)).eqTrans
        (vS.eqSymm.eqTrans pv.wk)
    exact (CyclotomicExactDivides.zero_case_factor k z Prf.hyp0).eqTrans (qmul_congr (.eqRefl _) one')
  · let Δ := (divisorDegree k ≐ succ (pred (divisorDegree k))) :: Γ
    have he : Δ ⊢[PRAAx] le one (CyclotomicProgramTable.cyclotomicDegree (succ k)) :=
      phi_degree_positive (succ k) (zero_lt_succ _)
    exact (CyclotomicExactDivides.positive_factor k hk.wk he Prf.hyp0 z).eqTrans
      (qmul_congr (.eqRefl _) pv.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesProducts
