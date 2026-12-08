import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramCofactor
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Integer coefficient lists, their products, and one exact-division step

A *coefficient list* `C` is a list of rational codes in descending order: it stands for
`C_0·X^(L−1) + … + C_(L−1)`, `L = length C`. It is *good* (`goodList C`) when `L ≥ 1` and every
entry has denominator one. For a monic list (`C_0 = 1`) the row list `tailRows C` (the `L−1` rows
`C_1, …, C_(L−1)`, each of length one) is the row form used by the rational monic division of
`CyclotomicProgramCofactor`.

Programs and facts, for arbitrary terms:

* `tailRows C`: length `L−1`, row shape, integer rows when `C` is good;
* `binomialFull k`: the coefficient list `1, 0, …, 0, −1` of `X^(k+1) − 1`; good;
* `product_good`: the rational convolution product
  `RationalPolynomialProductGaussianEmbedding.product` of two good lists is good;
* `cyclotomicStep P k`: from a list `P` of degree `D = L−1`, the list of the quotient of
  `X^(k+1) − 1` by the monic polynomial `X^D + P_1·X^(D−1) + … + P_D`: if `D = 0` this is
  `binomialFull k`; otherwise the last `k+2−D` quotient digits of
  `cofactorProgram (tailRows P) D k` (the indices are clamped to the last digit, so that the
  program is defined for every input); `cyclotomic_step_good`: the result is good when `P` is.

Nothing is assumed. In particular nothing here says that the division is exact or that the
leading kept digit is one; see `CyclotomicProgramCyclotomicLevel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramMonicLists

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMonicReduction (singleton singleton_lookup singleton_length)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalPolynomialProductGaussianEmbedding (product product_length)
open CyclotomicRowsIntegerScalars
open CyclotomicRowsIntegerCompanion (integerRows integerEntriesSyntax)
open CyclotomicProgramBinomialRows (binomialValue binomial_value_congr)
open CyclotomicProgramCofactor (cofactorProgram cofactorValue program_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode
  subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Good lists -/

/-- A nonempty list of rational codes with denominator one. -/
def goodList (C : PTm n) : Fm PTm n := le one (length C) ⋏ integerEntries C (length C)

ipra_subst goodList

def goodSyntax (C : PTm n) : BFm n :=
  .and (BFm.le one (length C)) (integerEntriesSyntax C (length C))
theorem good_formula (C : PTm n) : formula (goodSyntax C) = goodList C := rfl

theorem good_congr {C D : PTm n} (h : Γ ⊢[PRAAx] C ≐ D) (hC : Γ ⊢[PRAAx] goodList C) :
    Γ ⊢[PRAAx] goodList D := by
  have out := Prf.eqSubst (Γ := Γ) (goodList (var 0) : Fm PTm 1) ![C] ![D]
    (fun i => by fin_cases i; exact h) (by simpa using hC)
  simpa using out

theorem good_positive {C : PTm n} (hC : Γ ⊢[PRAAx] goodList C) :
    Γ ⊢[PRAAx] length C ≐ succ (pred (length C)) :=
  Common.pos_of_one_le hC.andE₁

/-- A list of length `L ≥ 1` whose first `L` entries are integers is good. -/
theorem good_of_entries {C L : PTm n} (hL : Γ ⊢[PRAAx] length C ≐ succ L)
    (h : Γ ⊢[PRAAx] integerEntries C (succ L)) : Γ ⊢[PRAAx] goodList C :=
  .andI (lt_congr (.eqRefl _) hL.eqSymm (zero_lt_succ _)) (entries_congr (.eqRefl _) hL.eqSymm h)

/-! ### Rows of a monic list -/

def tailBody : PTm 2 := singleton (entry (var 1) (succ (var 0)))

/-- The rows `C_1, …, C_(L−1)` of the monic polynomial with coefficient list `C`. -/
def tailRows (C : PTm n) : PTm n := sequence tailBody (pred (length C)) C

ipra_subst tailRows

theorem tail_rows_length (C : PTm n) : Γ ⊢[PRAAx] length (tailRows C) ≐ pred (length C) :=
  sequence_length _ _ _

theorem tail_row_lookup (C r : PTm n) (hr : Γ ⊢[PRAAx] lt r (pred (length C))) :
    Γ ⊢[PRAAx] entry (tailRows C) r ≐ singleton (entry C (succ r)) := by
  refine (sequence_decode tailBody hr).eqTrans ?_
  simp only [tailBody, inst2, GaussianRationalMonicReduction.subst_singleton, subst_entry,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem tail_rows_shape (C : PTm n) : Γ ⊢[PRAAx] rowShape (tailRows C) (pred (length C)) zero := by
  unfold rowShape
  ipra_enter [hr]
  exact (congrFst (tail_row_lookup _ _ hr)).eqTrans (singleton_length _)

theorem tail_entry_integer (C r s : PTm n) (hC : Γ ⊢[PRAAx] goodList C)
    (hr : Γ ⊢[PRAAx] lt r (pred (length C))) (hs : Γ ⊢[PRAAx] lt s (succ zero)) :
    Γ ⊢[PRAAx] denominatorOf (entry (entry (tailRows C) r) s) ≐ one := by
  have s0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hs) (zero_le _)
  have inside : Γ ⊢[PRAAx] lt (succ r) (length C) :=
    lt_congr (.eqRefl _) (good_positive hC).eqSymm ((succ_monus_succ _ _).eqTrans hr)
  exact (denominator_congr ((entry_congr (tail_row_lookup C r hr) s0).eqTrans (singleton_lookup _))).eqTrans
    (integer_entry_at _ _ _ hC.andE₂ inside)

theorem tail_rows_integer (C : PTm n) (hC : Γ ⊢[PRAAx] goodList C) :
    Γ ⊢[PRAAx] integerRows (tailRows C) (pred (length C)) zero := by
  unfold integerRows integerEntries
  ipra_enter [hr, hs] with [hC]
  exact tail_entry_integer _ _ _ hC hr hs

/-! ### The list of `X^(k+1) − 1` -/

def binomialFullBody : PTm 2 := binomialValue (var 1) (var 0)

/-- The coefficient list `1, 0, …, 0, −1` of `X^(k+1) − 1`. -/
def binomialFull (k : PTm n) : PTm n := sequence binomialFullBody (succ (succ k)) k

ipra_subst binomialFull

theorem binomial_full_lookup (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ k))) :
    Γ ⊢[PRAAx] entry (binomialFull k) i ≐ binomialValue k i := by
  refine (sequence_decode binomialFullBody hi).eqTrans ?_
  simp only [binomialFullBody, inst2, CyclotomicProgramBinomialRows.subst_binomialValue,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem binomial_full_good (k : PTm n) : Γ ⊢[PRAAx] goodList (binomialFull k) := by
  refine good_of_entries (sequence_length _ _ _) ?_
  unfold integerEntries
  ipra_enter [hi]
  exact (denominator_congr (binomial_full_lookup _ _ hi)).eqTrans
    (CyclotomicProgramBinomialRows.value_integer _ _)

/-! ### Products -/

theorem product_entry_integer (A B k : PTm n) (hA : Γ ⊢[PRAAx] goodList A) (hB : Γ ⊢[PRAAx] goodList B)
    (hk : Γ ⊢[PRAAx] lt k (length (product A B (pred (length A)) (pred (length B))))) :
    Γ ⊢[PRAAx] denominatorOf (entry (product A B (pred (length A)) (pred (length B))) k) ≐ one := by
  have iA := entries_congr (.eqRefl A) (good_positive hA) hA.andE₂
  have iB := entries_congr (.eqRefl B) (good_positive hB) hB.andE₂
  have below : Γ ⊢[PRAAx] le k (pred (length A)+pred (length B)) :=
    (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) (product_length _ _ _ _) hk)
  exact product_integer A B _ _ k iA iB below

/-- **The product of two good lists is good.** -/
theorem product_good (A B : PTm n) (hA : Γ ⊢[PRAAx] goodList A) (hB : Γ ⊢[PRAAx] goodList B) :
    Γ ⊢[PRAAx] goodList (product A B (pred (length A)) (pred (length B))) := by
  refine .andI (lt_congr (.eqRefl _) (product_length _ _ _ _).eqSymm (zero_lt_succ _)) ?_
  unfold integerEntries
  ipra_enter [hk] with [hA, hB]
  exact product_entry_integer _ _ _ hA hB hk

/-! ### The kept quotient digits -/

/-- The index of the `i`-th kept digit, `i + D + 1`, clamped to the last digit `k+2`. -/
def keptIndex (D k i : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus (i+succ D) (succ (succ k)))) (i+succ D) (succ (succ k))

def stripBody : PTm 2 :=
  entry (entry (fstT (var 1)) (keptIndex (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))) zero

/-- The digits of `Q` from place `D+1` on: the `k+2−D` coefficients of the quotient of
`X^(k+1) − 1` by a monic divisor of degree `D`. -/
def strip (Q D k : PTm n) : PTm n := sequence stripBody (succ (monus (succ k) D)) (pairT Q (pairT D k))

ipra_subst keptIndex [Signum.sg]
ipra_subst strip

theorem kept_index_range (D k i : PTm n) :
    Γ ⊢[PRAAx] lt (keptIndex D k i) (succ (succ (succ k))) := by
  refine .orE (lt_or_le (succ (succ k)) (i+succ D)) ?_ ?_
  · exact lt_congr (RationalArithmetic.select_one _ _ _ (Totatives.sg_lt Prf.hyp0)).eqSymm (.eqRefl _)
      (le_refl _)
  · exact lt_congr (RationalArithmetic.select_zero _ _ _ (Totatives.sg_le Prf.hyp0)).eqSymm (.eqRefl _)
      ((succ_monus_succ _ _).eqTrans Prf.hyp0)

theorem strip_lookup (Q D k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (monus (succ k) D))) :
    Γ ⊢[PRAAx] entry (strip Q D k) i ≐ entry (entry Q (keptIndex D k i)) zero := by
  refine (sequence_decode stripBody hi).eqTrans ?_
  simp only [stripBody, inst2, subst_entry, subst_keptIndex, subst_fstT, subst_sndT, Syn.subst_var,
    PTm.subst_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (entry (entry (var 0) (keptIndex (var 1) (var 2) (var 3))) zero : PTm 4)
    with [fst_pair Q (pairT D k), (congrFst (snd_pair Q (pairT D k))).eqTrans (fst_pair D k),
      (congrSnd (snd_pair Q (pairT D k))).eqTrans (snd_pair D k), Prf.eqRefl i]

/-! ### One division step -/

/-- The quotient digits of `X^(k+1) − 1` divided by the monic polynomial of the list `P`. -/
def quotientDigits (P k : PTm n) : PTm n := cofactorProgram (tailRows P) (pred (length P)) k

/-- **One step of the cyclotomic recursion.** The coefficient list of `(X^(k+1) − 1)/P`. -/
def cyclotomicStep (P k : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (pred (length P))) (binomialFull k)
    (strip (quotientDigits P k) (pred (length P)) k)

ipra_subst quotientDigits
ipra_subst cyclotomicStep [Signum.sg]

theorem strip_good (P k : PTm n) (hP : Γ ⊢[PRAAx] goodList P)
    (hD : Γ ⊢[PRAAx] le one (pred (length P))) :
    Γ ⊢[PRAAx] goodList (strip (quotientDigits P k) (pred (length P)) k) := by
  refine good_of_entries (sequence_length _ _ _) ?_
  unfold integerEntries
  ipra_enter [hi] with [hP, hD]
  let sP := Syn.shift P
  let sk := Syn.shift k
  let D := pred (length sP)
  let j := keptIndex D sk (var 0)
  exact (denominator_congr ((strip_lookup _ _ _ _ hi).eqTrans
    (program_entry (tailRows sP) D sk j (kept_index_range _ _ _)))).eqTrans
    (CyclotomicProgramCofactor.value_integer (tailRows sP) D sk j hD (tail_rows_shape sP)
      (tail_rows_integer sP hP) (kept_index_range _ _ _))

/-- **The division step preserves good lists.** -/
theorem cyclotomic_step_good (P k : PTm n) (hP : Γ ⊢[PRAAx] goodList P) :
    Γ ⊢[PRAAx] goodList (cyclotomicStep P k) := by
  refine .orE (zero_or_succ (pred (length P))) ?_ ?_
  · exact good_congr (RationalArithmetic.select_zero _ _ _
      ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero)).eqSymm (binomial_full_good k)
  · have hD : (pred (length P) ≐ succ (pred (pred (length P)))) :: Γ ⊢[PRAAx] le one (pred (length P)) :=
      lt_congr (.eqRefl _) Prf.hyp0.eqSymm (zero_lt_succ _)
    exact good_congr (RationalArithmetic.select_one _ _ _
      ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _))).eqSymm (strip_good P k hP.wk hD)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramMonicLists
