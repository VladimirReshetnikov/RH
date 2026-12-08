import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionTriangularSolve
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# The solution columns of forward substitution are unitriangular

For a signed table `T`, the column `j` of the solution of
`SourceCoefficientReductionTriangularSolve` satisfies `V[i] = [i = j] - Σ_{s < i} T[i][s] · V[s]`.
So, with no hypothesis on `T`:

* `solution_zero_above`: for `i < j` (and `i < N`) the entry `i` of the column `j` is a signed pair
  of the integer zero, `fstT V[i] = sndT V[i]`;
* `solution_unit_diagonal`: for `j < N` the entry `j` of the column `j` is a signed pair of the
  integer one, `fstT V[j] = succ (sndT V[j])`.

The statements are for arbitrary terms in an arbitrary context. The first is proved by induction on
`i` for the bounded formula `zeroPrefix T N j i` (all entries above `i` are zero).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiSolutionUnit

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionTriangularSolve
  (solutionColumn subst_solutionColumn solution_balance lowerPos lowerNeg posBody negBody rowData subst_rowData
    pos_body_at neg_body_at productPos productNeg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every entry of the solution column `j` above `i` is a signed pair of the integer zero. -/
def zeroPrefix (T N j i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift i) ⟶
    fstT (entry (solutionColumn (Syn.shift T) (Syn.shift N) (Syn.shift j)) (var 0)) ≐
      sndT (entry (solutionColumn (Syn.shift T) (Syn.shift N) (Syn.shift j)) (var 0)))

ipra_subst zeroPrefix [subst_up_shift', subst_lt, subst_entry, subst_solutionColumn, subst_fstT, subst_sndT]

theorem zero_prefix_at (T N j i s : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix T N j i) (hs : Γ ⊢[PRAAx] lt s i) :
    Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) s) ≐ sndT (entry (solutionColumn T N j) s) := by
  ipra_elim h at s with [hs] using [zeroPrefix, subst_entry, subst_solutionColumn, subst_fstT, subst_sndT]

private theorem product_parts_equal (T N j i s : PTm n)
    (h : Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) s) ≐ sndT (entry (solutionColumn T N j) s)) :
    Γ ⊢[PRAAx] inst2 posBody s (rowData T (solutionColumn T N j) i) ≐
      inst2 negBody s (rowData T (solutionColumn T N j) i) :=
  (pos_body_at T _ i s).eqTrans
    ((congrAdd (congrMul (.eqRefl _) h) (congrMul (.eqRefl _) h.eqSymm) :
      Γ ⊢[PRAAx] productPos T (solutionColumn T N j) i s ≐ productNeg T (solutionColumn T N j) i s).eqTrans
      (neg_body_at T _ i s).eqSymm)

/-- If the entries above `i` are zero, the two partial sums of the row `i` are equal. -/
private theorem lower_sums_equal (T N j i : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix T N j i) :
    Γ ⊢[PRAAx] lowerPos T (solutionColumn T N j) i ≐ lowerNeg T (solutionColumn T N j) i := by
  refine sum_congr_bounded posBody negBody _ _ i ?_
  ipra_enter [hs] with [h] using [subst_zeroPrefix, subst_rowData, subst_solutionColumn]
  exact product_parts_equal _ _ _ _ (var 0) (zero_prefix_at _ _ _ _ (var 0) h hs)

private theorem zero_step (T N j i : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix T N j i) (hij : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) i) ≐ sndT (entry (solutionColumn T N j) i) := by
  have balance := solution_balance T N j i hi
  have sums := lower_sums_equal T N j i h
  have bit : Γ ⊢[PRAAx] eqb i j ≐ zero := eqb_of_ne (Common.ne_of_lt hij)
  ipra_lc natEq balance - natEq sums + natEq bit

/-- The invariant: for `i ≤ j` and `i ≤ N` the entries above `i` are zero. -/
def prefixLaw (T N j i : PTm n) : Fm PTm n := le i j ⟶ (le i N ⟶ zeroPrefix T N j i)

ipra_subst prefixLaw [subst_le, subst_zeroPrefix]

private def prefixSyntax (T N j i : PTm n) : BFm n :=
  .imp (.le i j) (.imp (.le i N)
    (.all i (.eq (fstT (entry (solutionColumn (Syn.shift T) (Syn.shift N) (Syn.shift j)) (var 0)))
      (sndT (entry (solutionColumn (Syn.shift T) (Syn.shift N) (Syn.shift j)) (var 0))))))

private theorem prefix_formula (T N j i : PTm n) : formula (prefixSyntax T N j i) = prefixLaw T N j i := rfl

private theorem base_law (T N j : PTm n) : Γ ⊢[PRAAx] prefixLaw T N j zero := by
  unfold prefixLaw zeroPrefix
  refine .impI (.impI ?_)
  ipra_enter [hs] using [subst_entry, subst_solutionColumn, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero]
  exact lt_zero_absurd _ hs

private theorem next_entry (T N j i s : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix T N j i) (hij : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] lt i N) (hs : Γ ⊢[PRAAx] lt s (succ i)) :
    Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) s) ≐ sndT (entry (solutionColumn T N j) s) := by
  refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ hs)) ?_ ?_
  · exact zero_prefix_at T N j i s h.wk Prf.hyp0
  · have same : (s ≐ i) :: Γ ⊢[PRAAx] entry (solutionColumn T N j) s ≐ entry (solutionColumn T N j) i :=
      entry_congr (.eqRefl _) Prf.hyp0
    exact (congrFst same).eqTrans ((zero_step T N j i h.wk hij.wk hi.wk).eqTrans (congrSnd same).eqSymm)

private theorem next_law (T N j i : PTm n) (ih : Γ ⊢[PRAAx] prefixLaw T N j i) :
    Γ ⊢[PRAAx] prefixLaw T N j (succ i) := by
  unfold prefixLaw
  refine .impI (.impI ?_)
  have hij : le (succ i) N :: le (succ i) j :: Γ ⊢[PRAAx] lt i j := Prf.hyp1
  have hi : le (succ i) N :: le (succ i) j :: Γ ⊢[PRAAx] lt i N := Prf.hyp0
  have prev : le (succ i) N :: le (succ i) j :: Γ ⊢[PRAAx] zeroPrefix T N j i :=
    (Prf.impE ih.wk.wk (le_of_lt hij)).impE (le_of_lt hi)
  unfold zeroPrefix
  ipra_enter [hs] with [prev, hij, hi] using [subst_zeroPrefix, subst_lt, subst_entry, subst_solutionColumn,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ]
  exact next_entry _ _ _ _ (var 0) prev hij hi hs

/-- For `i ≤ j` and `i ≤ N` the entries of the solution column `j` above `i` are zero. -/
theorem zero_prefix (T N j i : PTm n) (hij : Γ ⊢[PRAAx] le i j) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] zeroPrefix T N j i := by
  let P := prefixLaw (Syn.shift T) (Syn.shift N) (Syn.shift j) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_prefixLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base_law T N j
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_prefixLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      next_law (Syn.shift T) (Syn.shift N) (Syn.shift j) (var 0)
        (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (prefix_formula (Syn.shift T) (Syn.shift N) (Syn.shift j) (var 0)) h0 hs
  rw [prefix_formula] at all
  have law : Γ ⊢[PRAAx] prefixLaw T N j i := by ipra_elim all at i
  exact (Prf.impE law hij).impE hi

/-- For `i < j` and `i < N` the entry `i` of the solution column `j` is a signed pair of the
integer zero. -/
theorem solution_zero_above (T N j i : PTm n) (hij : Γ ⊢[PRAAx] lt i j) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) i) ≐ sndT (entry (solutionColumn T N j) i) :=
  zero_step T N j i (zero_prefix T N j i (le_of_lt hij) (le_of_lt hi)) hij hi

/-- For `j < N` the entry `j` of the solution column `j` is a signed pair of the integer one. -/
theorem solution_unit_diagonal (T N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) j) ≐ succ (sndT (entry (solutionColumn T N j) j)) := by
  have balance := solution_balance T N j j hj
  have sums := lower_sums_equal T N j j (zero_prefix T N j j (le_refl j) (le_of_lt hj))
  have bit : Γ ⊢[PRAAx] eqb j j ≐ one := eqb_of_eq (.eqRefl j)
  ipra_lc natEq balance - natEq sums + natEq bit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiSolutionUnit
