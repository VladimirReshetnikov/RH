import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramMonicLists

/-!
# The product over the proper divisors

Notation as in `CyclotomicProgramMonicLists`: coefficient lists are lists of rational codes in
descending order, and `goodList C` says that `C` is nonempty with integer entries. `T` is a table
of coefficient lists (`entry T d` is the list of index `d`).

The program `divisorProduct T m` multiplies, for `d = 1, …, m−1` in turn, the lists `entry T d`
with `d ∣ m` (the test is `rem m d = 0`), starting from the constant list `1`. It is a binary
recursion `divisorStage T m d` on the number `d` of indices read.

Proved, for arbitrary terms:

* `stage_zero`, `stage_succ`: the recursion equations;
* `divisor_product_good`: if the first `m` lists of `T` are good (`tableGood T m`), the product is
  good (the fold invariant is proved by bounded-formula induction).

Nothing is assumed beyond `tableGood T m`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramDivisorProduct

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianRationalMonicReduction (singleton singleton_lookup singleton_length)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalPolynomialProductGaussianEmbedding (product)
open CyclotomicRowsIntegerScalars
open CyclotomicProgramMonicLists (goodList goodSyntax good_formula good_congr good_of_entries
  product_good subst_goodList)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Tables of good lists -/

/-- The first `L` lists of the table `T` are good. -/
def tableGood (T L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ goodList (entry (Syn.shift T) (var 0)))

ipra_subst tableGood [Syn.subst_shift, Syn.shift_subst]

def tableGoodSyntax (T L : PTm n) : BFm n := .all L (goodSyntax (entry (Syn.shift T) (var 0)))
theorem table_good_formula (T L : PTm n) : formula (tableGoodSyntax T L) = tableGood T L := rfl

theorem table_good_at (T L d : PTm n) (h : Γ ⊢[PRAAx] tableGood T L) (hd : Γ ⊢[PRAAx] lt d L) :
    Γ ⊢[PRAAx] goodList (entry T d) := by
  have rule : Γ ⊢[PRAAx] lt d L ⟶ goodList (entry T d) := by
    simpa [tableGood] using h.allE d
  exact .impE rule hd

/-! ### The program -/

/-- Multiply `A` by `T_d` when `1 ≤ d` and `rem m d = 0`. -/
def divisorStep (T m d A : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg d) A
    (RationalArithmetic.select (Signum.sg (rem m d))
      (product A (entry T d) (pred (length A)) (pred (length (entry T d)))) A)

ipra_subst divisorStep [Signum.sg]

def divisorStepF : PR 4 := PTm.toPR (divisorStep (var 0) (var 1) (var 2) (var 3))
def divisorInitial : PTm 1 := singleton scalarOne
def divisorStepBody : PTm 3 := app divisorStepF ![fstT (var 2), sndT (var 2), var 0, var 1]
def divisorStageF : PR 2 := rec2 divisorInitial divisorStepBody

/-- The product of the lists `T_e` over the divisors `1 ≤ e < d` of `m`. -/
def divisorStage (T m d : PTm n) : PTm n := ap2 divisorStageF d (pairT T m)

/-- **The product over the proper divisors** `1 ≤ d < m` of `m` of the lists `T_d`. -/
def divisorProduct (T m : PTm n) : PTm n := divisorStage T m m

ipra_subst divisorStage
ipra_subst divisorProduct

theorem step_program (T m d A : PTm n) :
    Γ ⊢[PRAAx] app divisorStepF ![T, m, d, A] ≐ divisorStep T m d A := by
  simpa [divisorStepF] using
    toPR_eq (Γ := Γ) (divisorStep (var 0) (var 1) (var 2) (var 3) : PTm 4) ![T, m, d, A]

theorem step_congr {T T' m m' d A : PTm n} (hT : Γ ⊢[PRAAx] T ≐ T') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] divisorStep T m d A ≐ divisorStep T' m' d A := by
  ipra_congr (divisorStep (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hT, hm, Prf.eqRefl d, Prf.eqRefl A]

theorem stage_zero (T m : PTm n) : Γ ⊢[PRAAx] divisorStage T m zero ≐ singleton scalarOne := by
  have e := rec2_zero (Γ := Γ) divisorInitial divisorStepBody (pairT T m)
  simp only [divisorInitial, GaussianRationalMonicReduction.subst_singleton,
    RationalGaussianEmbedding.subst_scalarOne] at e
  exact e

theorem stage_succ (T m d : PTm n) :
    Γ ⊢[PRAAx] divisorStage T m (succ d) ≐ divisorStep T m d (divisorStage T m d) := by
  have e : Γ ⊢[PRAAx] divisorStage T m (succ d) ≐
      app divisorStepF ![fstT (pairT T m), sndT (pairT T m), d, divisorStage T m d] :=
    rec2_succ_app divisorInitial divisorStepF ![fstT (var 2), sndT (var 2), var 0, var 1] d (pairT T m) _
      (by funext i; fin_cases i <;> simp <;> rfl)
  exact e.eqTrans ((step_program _ _ _ _).eqTrans (step_congr (fst_pair T m) (snd_pair T m)))

/-! ### Good products -/

theorem unit_good : Γ ⊢[PRAAx] goodList (singleton (scalarOne : PTm n)) := by
  refine good_of_entries (singleton_length _) ?_
  unfold integerEntries
  ipra_enter [hi]
  have i0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hi) (zero_le _)
  exact (denominator_congr ((entry_congr (.eqRefl _) i0).eqTrans (singleton_lookup _))).eqTrans
    integer_one

theorem step_good (T m d A : PTm n) (hT : Γ ⊢[PRAAx] tableGood T m) (hd : Γ ⊢[PRAAx] lt d m)
    (hA : Γ ⊢[PRAAx] goodList A) : Γ ⊢[PRAAx] goodList (divisorStep T m d A) := by
  refine .orE (zero_or_succ d) ?_ ?_
  · exact good_congr (RationalArithmetic.select_zero _ _ _
      ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero)).eqSymm hA.wk
  · refine good_congr (RationalArithmetic.select_one _ _ _
      ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _))).eqSymm ?_
    refine .orE (zero_or_succ (rem m d)) ?_ ?_
    · exact good_congr (RationalArithmetic.select_zero _ _ _
        ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero)).eqSymm
        (product_good A (entry T d) hA.wk.wk (table_good_at T m d hT.wk.wk hd.wk.wk))
    · exact good_congr (RationalArithmetic.select_one _ _ _
        ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _))).eqSymm hA.wk.wk

/-- The invariant of the fold. -/
def stageGood (T m d : PTm n) : Fm PTm n := le d m ⟶ goodList (divisorStage T m d)

ipra_subst stageGood

def stageGoodSyntax (T m d : PTm n) : BFm n := .imp (BFm.le d m) (goodSyntax (divisorStage T m d))
theorem stage_good_formula (T m d : PTm n) : formula (stageGoodSyntax T m d) = stageGood T m d := rfl

theorem stage_base (T m : PTm n) : Γ ⊢[PRAAx] stageGood T m zero :=
  .impI (good_congr (stage_zero T m).eqSymm unit_good)

theorem stage_step (T m d : PTm n) (hT : Γ ⊢[PRAAx] tableGood T m)
    (ih : Γ ⊢[PRAAx] stageGood T m d) : Γ ⊢[PRAAx] stageGood T m (succ d) := by
  refine .impI ?_
  have prev : le (succ d) m :: Γ ⊢[PRAAx] goodList (divisorStage T m d) :=
    .impE ih.wk (le_trans (le_succ_self _) Prf.hyp0)
  exact good_congr (stage_succ T m d).eqSymm (step_good T m d _ hT.wk Prf.hyp0 prev)

/-- Every stage of the fold of a table of good lists is good. -/
theorem stage_good (T m d : PTm n) (hT : Γ ⊢[PRAAx] tableGood T m) (hd : Γ ⊢[PRAAx] le d m) :
    Γ ⊢[PRAAx] goodList (divisorStage T m d) := by
  have ts : Γ.map Fm.shift ⊢[PRAAx] tableGood (Syn.shift T) (Syn.shift m) := by
    simpa only [Fm.shift, subst_tableGood, Syn.shift] using hT.shift
  let S := stageGoodSyntax (Syn.shift T) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (stageGood (Syn.shift T) (Syn.shift m) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, stage_good_formula, subst_stageGood, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      exact stage_base T m
    · simp only [S, stage_good_formula, subst_stageGood, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      exact stage_step _ _ _ ts.wk Prf.hyp0
  have at_d : Γ ⊢[PRAAx] stageGood T m d := by
    ipra_elim all at d using [subst_stageGood]
  exact .impE at_d hd

/-- **The divisor product of a table of good lists is good.** -/
theorem divisor_product_good (T m : PTm n) (hT : Γ ⊢[PRAAx] tableGood T m) :
    Γ ⊢[PRAAx] goodList (divisorProduct T m) :=
  stage_good T m m hT (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramDivisorProduct
