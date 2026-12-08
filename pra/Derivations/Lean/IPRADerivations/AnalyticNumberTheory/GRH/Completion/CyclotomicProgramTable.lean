import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramDivisorProduct

/-!
# The cyclotomic program

The cyclotomic polynomials are computed by their standard recursive definition
`Φ_n = (X^n − 1) / ∏_{d ∣ n, d < n} Φ_d`, with course-of-values recursion through a table:
`table N` is the list of the coefficient lists of `Φ_0, Φ_1, …, Φ_N` (descending order; `Φ_0` is the
constant list `1` and is never read), and

  `table (N+1) = table N ++ [cyclotomicStep (divisorProduct (table N) (N+1)) N]`,

where `divisorProduct T m` multiplies the lists `T_d` over `1 ≤ d < m`, `d ∣ m`
(`CyclotomicProgramDivisorProduct`), and `cyclotomicStep P N` is the list of the quotient of
`X^(N+1) − 1` by the monic polynomial of `P` (the last `N+2−deg P` quotient digits of the exact
rational monic division of `CyclotomicProgramCofactor`; `X^(N+1) − 1` itself when `deg P = 0`).

Definitions: `cyclotomicList n` (the coefficient list of `Φ_n`), `cyclotomicDegree n` (its length
minus one) and `cyclotomicRow n = tailRows (cyclotomicList n)` (the rows `Φ_n[1], …, Φ_n[deg]` of
length one, the form `F` used by the final-level theorems).

Proved, for arbitrary terms:

* `table_length`, `table_entry`: `table N` has `N+1` entries and `entry (table N) d` is
  `cyclotomicList d` for `d ≤ N`; `cyclotomic_list_succ`: the recursion equation of `Φ_(N+1)`;
* `table_good`, `cyclotomic_list_good`: every computed list is nonempty with integer entries;
* `cyclotomic_row_length`, `cyclotomic_row_shape`, `cyclotomic_row_integer`: the rows of `Φ_n`
  are `cyclotomicDegree n` integer rows of length one.

Not proved here (see `CyclotomicProgramCyclotomicLevel`, where they are named hypotheses): that
every division in the recursion is exact (so that the leading kept digit is one and
`Φ_n ∣ X^n − 1`), and that `cyclotomicDegree n = φ(n)` (which needs `Σ_{d∣n} φ(d) = n`,
`SumPhi.sum_phi_at`, together with the exactness).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMonicReduction (singleton singleton_lookup singleton_length)
open RationalGaussianEmbedding (scalarOne)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicProgramMonicLists (goodList goodSyntax good_formula good_congr cyclotomicStep
  cyclotomic_step_good tailRows tail_rows_length tail_rows_shape tail_rows_integer subst_goodList)
open CyclotomicProgramDivisorProduct (tableGood tableGoodSyntax table_good_formula table_good_at
  divisorProduct divisor_product_good subst_tableGood unit_good)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length append
  append_length append_left append_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The table -/

/-- From the table of `Φ_0, …, Φ_N`, the table of `Φ_0, …, Φ_(N+1)`. -/
def tableStep (T N : PTm n) : PTm n :=
  append T (singleton (cyclotomicStep (divisorProduct T (succ N)) N))

ipra_subst tableStep

def tableStepF : PR 2 := PTm.toPR (tableStep (var 0) (var 1))
def tableInitial : PTm 1 := singleton (singleton scalarOne)
def tableBody : PTm 3 := app tableStepF ![var 1, var 0]
def tableF : PR 2 := rec2 tableInitial tableBody

/-- **The table of cyclotomic polynomials** `Φ_0, …, Φ_N` (coefficient lists). -/
def table (N : PTm n) : PTm n := ap2 tableF N zero

/-- The coefficient list of the `n`-th cyclotomic polynomial. -/
def cyclotomicList (N : PTm n) : PTm n := entry (table N) N
/-- The degree of the computed list. -/
def cyclotomicDegree (N : PTm n) : PTm n := pred (length (cyclotomicList N))
/-- **The rows of `Φ_n`**: the coefficients after the leading one, as rows of length one. -/
def cyclotomicRow (N : PTm n) : PTm n := tailRows (cyclotomicList N)

ipra_subst table
ipra_subst cyclotomicList
ipra_subst cyclotomicDegree
ipra_subst cyclotomicRow

theorem step_program (T N : PTm n) : Γ ⊢[PRAAx] app tableStepF ![T, N] ≐ tableStep T N := by
  simpa [tableStepF] using toPR_eq (Γ := Γ) (tableStep (var 0) (var 1) : PTm 2) ![T, N]

theorem table_zero : Γ ⊢[PRAAx] table (zero : PTm n) ≐ singleton (singleton scalarOne) := by
  have e := rec2_zero (Γ := Γ) tableInitial tableBody (zero : PTm n)
  simp only [tableInitial, GaussianRationalMonicReduction.subst_singleton,
    RationalGaussianEmbedding.subst_scalarOne] at e
  exact e

theorem table_succ (N : PTm n) : Γ ⊢[PRAAx] table (succ N) ≐ tableStep (table N) N := by
  have e : Γ ⊢[PRAAx] table (succ N) ≐ app tableStepF ![table N, N] :=
    rec2_succ_app tableInitial tableStepF ![var 1, var 0] N zero _
      (by funext i; fin_cases i <;> simp <;> rfl)
  exact e.eqTrans (step_program _ _)

theorem table_length (N : PTm n) : Γ ⊢[PRAAx] length (table N) ≐ succ N := by
  have all : Γ ⊢[PRAAx] .all (length (table (var 0)) ≐ succ (var 0)) := by
    ipra_qfind [subst_length, subst_table]
    · exact (congrFst table_zero).eqTrans (singleton_length _)
    · exact (congrFst (table_succ (var 0))).eqTrans ((append_length _ _).eqTrans
        ((congrAdd Prf.hyp0 (singleton_length _)).eqTrans (by ipra_ring)))
  simpa only [Fm.subst_eq, subst_length, subst_table, PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE N

/-- The last entry of `table (N+1)`. -/
theorem table_last (N : PTm n) : Γ ⊢[PRAAx] entry (table (succ N)) (succ N) ≐
    cyclotomicStep (divisorProduct (table N) (succ N)) N := by
  have place : Γ ⊢[PRAAx] succ N ≐ length (table N)+zero :=
    (table_length N).eqSymm.eqTrans (add_zero _).eqSymm
  exact (entry_congr (table_succ N) place).eqTrans
    ((append_right (lt_congr (.eqRefl _) (singleton_length _).eqSymm (zero_lt_succ zero))).eqTrans
      (singleton_lookup _))

/-- The earlier entries of the table do not change. -/
theorem table_earlier (N d : PTm n) (hd : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] entry (table (succ N)) d ≐ entry (table N) d :=
  (entry_congr (table_succ N) (.eqRefl _)).eqTrans
    (append_left (lt_congr (.eqRefl _) (table_length N).eqSymm ((succ_monus_succ _ _).eqTrans hd)))

theorem entry_base (d : PTm n) :
    Γ ⊢[PRAAx] le d zero ⟶ entry (table zero) d ≐ entry (table d) d := by
  refine .impI ?_
  have d0 : le d zero :: Γ ⊢[PRAAx] d ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
  exact entry_congr (congrAp2 tableF d0.eqSymm (.eqRefl _)) (.eqRefl _)

theorem entry_step (N d : PTm n)
    (ih : Γ ⊢[PRAAx] le d N ⟶ entry (table N) d ≐ entry (table d) d) :
    Γ ⊢[PRAAx] le d (succ N) ⟶ entry (table (succ N)) d ≐ entry (table d) d := by
  refine .impI ?_
  refine .orE (lt_or_le d (succ N)) ?_ ?_
  · have below : lt d (succ N) :: le d (succ N) :: Γ ⊢[PRAAx] le d N :=
      (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
    exact (table_earlier _ _ below).eqTrans (.impE ih.wk.wk below)
  · have same : le (succ N) d :: le d (succ N) :: Γ ⊢[PRAAx] d ≐ succ N := le_antisymm Prf.hyp1 Prf.hyp0
    exact entry_congr (congrAp2 tableF same.eqSymm (.eqRefl _)) (.eqRefl _)

/-- **The table reads the computed lists**: `entry (table N) d = cyclotomicList d` for `d ≤ N`. -/
theorem table_entry (N d : PTm n) (hd : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] entry (table N) d ≐ cyclotomicList d := by
  let S : BFm (n+1) := .imp (BFm.le (Syn.shift d) (var 0))
    (.eq (entry (table (var 0)) (Syn.shift d)) (entry (table (Syn.shift d)) (Syn.shift d)))
  have all : Γ ⊢[PRAAx] .all (le (Syn.shift d) (var 0) ⟶
      entry (table (var 0)) (Syn.shift d) ≐ entry (table (Syn.shift d)) (Syn.shift d)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, subst_entry,
        subst_table, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero]
      exact entry_base d
    · simp only [S, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, subst_entry,
        subst_table, Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_zero]
      exact entry_step (var 0) (Syn.shift d) Prf.hyp0
  have at_N : Γ ⊢[PRAAx] le d N ⟶ entry (table N) d ≐ entry (table d) d := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_entry, subst_table, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact .impE at_N hd

/-- **The recursion equation.** `Φ_(N+1)` is the quotient of `X^(N+1) − 1` by the product of the
computed `Φ_d` over the proper divisors `d` of `N+1`. -/
theorem cyclotomic_list_succ (N : PTm n) : Γ ⊢[PRAAx] cyclotomicList (succ N) ≐
    cyclotomicStep (divisorProduct (table N) (succ N)) N :=
  table_last N

/-! ### Integrality -/

theorem table_good_base : Γ ⊢[PRAAx] tableGood (table (zero : PTm n)) (succ zero) := by
  unfold tableGood
  ipra_enter [hd]
  have d0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hd) (zero_le _)
  exact good_congr ((singleton_lookup _).eqSymm.eqTrans
    (entry_congr table_zero.eqSymm d0.eqSymm)) unit_good

theorem table_good_step (N : PTm n) (ih : Γ ⊢[PRAAx] tableGood (table N) (succ N)) :
    Γ ⊢[PRAAx] tableGood (table (succ N)) (succ (succ N)) := by
  have last : Γ ⊢[PRAAx] goodList (entry (table (succ N)) (succ N)) :=
    good_congr (table_last N).eqSymm
      (cyclotomic_step_good _ N (divisor_product_good (table N) (succ N) ih))
  unfold tableGood
  ipra_enter [hd] with [ih, last]
  refine .orE (lt_or_le (var 0) (succ (Syn.shift N))) ?_ ?_
  · exact good_congr (table_earlier _ _ ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0)).eqSymm
      (table_good_at _ _ _ ih.wk Prf.hyp0)
  · have same := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hd.wk) Prf.hyp0
    exact good_congr (entry_congr (.eqRefl _) same.eqSymm) last.wk

/-- **Every list of the table is good.** -/
theorem table_good (N : PTm n) : Γ ⊢[PRAAx] tableGood (table N) (succ N) := by
  let S := tableGoodSyntax (table (var 0 : PTm (n+1))) (succ (var 0))
  have all : Γ ⊢[PRAAx] .all (tableGood (table (var 0 : PTm (n+1))) (succ (var 0))) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, table_good_formula, subst_tableGood, subst_table, PTm.subst_succ, Syn.subst_var,
        Syn.inst_zero]
      exact table_good_base
    · simp only [S, table_good_formula, subst_tableGood, subst_table, PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero]
      exact table_good_step _ Prf.hyp0
  simpa only [subst_tableGood, subst_table, PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE N

theorem cyclotomic_list_good (N : PTm n) : Γ ⊢[PRAAx] goodList (cyclotomicList N) :=
  table_good_at _ _ _ (table_good N) (le_refl _)

/-! ### The rows -/

theorem cyclotomic_row_length (N : PTm n) :
    Γ ⊢[PRAAx] length (cyclotomicRow N) ≐ cyclotomicDegree N :=
  tail_rows_length _

theorem cyclotomic_row_shape (N : PTm n) :
    Γ ⊢[PRAAx] rowShape (cyclotomicRow N) (cyclotomicDegree N) zero :=
  tail_rows_shape _

/-- **The rows of the computed `Φ_n` are integers.** -/
theorem cyclotomic_row_integer (N : PTm n) :
    Γ ⊢[PRAAx] integerRows (cyclotomicRow N) (cyclotomicDegree N) zero :=
  tail_rows_integer _ (cyclotomic_list_good N)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
