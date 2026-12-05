import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant

/-! The retained determinant words index their factors by column,
so a changed column changes the same factor in every retained word. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantColumnLinearity

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit digit_bound subst_count subst_digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueDeterminant (factorAddition subst_factorAddition product_term_one_factor_add
  residueDeterminant residue_determinant_add_terms_at)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def columnAdditionAt (q D S A B m c i : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶
    factorAddition (Syn.shift q) (Syn.shift D) (Syn.shift c) (var 0)
      (cell (Syn.shift S) (Syn.shift i) (var 0))
      (cell (Syn.shift A) (Syn.shift i) (var 0))
      (cell (Syn.shift B) (Syn.shift i) (var 0)))

ipra_subst columnAdditionAt [subst_factorAddition, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- Column `c` of `S` is the entrywise residue sum of the other two columns,
and the three matrices agree on every other column. -/
def columnAddition (q D S A B m c : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ columnAdditionAt (Syn.shift q) (Syn.shift D)
    (Syn.shift S) (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift c) (var 0))

ipra_subst columnAddition [subst_columnAdditionAt, Syn.subst_shift, Syn.shift_subst]

theorem column_addition_at (q D S A B m c i j : PTm k)
    (h : Γ ⊢[PRAAx] columnAddition q D S A B m c)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] factorAddition q D c j (cell S i j) (cell A i j) (cell B i j) := by
  have row : Γ ⊢[PRAAx] lt i m ⟶ columnAdditionAt q D S A B m c i := by
    ipra_simpa_inst [columnAddition, Fm.subst_imp, subst_lt, subst_columnAdditionAt] using Prf.allE i h
  have column : Γ ⊢[PRAAx] lt j m ⟶ factorAddition q D c j (cell S i j) (cell A i j) (cell B i j) := by
    ipra_simpa_inst [columnAdditionAt, Fm.subst_imp, subst_lt, subst_factorAddition, subst_cell] using
      Prf.allE j (row.impE hi)
  exact column.impE hj

/-- The literal signed residue determinant is additive in the indicated column. -/
theorem residue_determinant_column_add_at (q T D U S A B m c l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hc : Γ ⊢[PRAAx] lt c m)
    (h : Γ ⊢[PRAAx] columnAddition q D S A B m c) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U S m) l ≐
      rem (entry (residueDeterminant q T D U A m) l + entry (residueDeterminant q T D U B m) l) q := by
  refine residue_determinant_add_terms_at q T D U S A B m l hq hl (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let S' := Syn.shift S
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let c' := Syn.shift c
  let s : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have hc' : Δ ⊢[PRAAx] lt c' m' := (Order.shift_lt hc).wk
  have h' : Δ ⊢[PRAAx] columnAddition q' D' S' A' B' m' c' := by
    simpa only [Δ, q', D', S', A', B', m', c', Fm.shift, Syn.shift, subst_columnAddition] using h.shift.wk
  refine product_term_one_factor_add q' T' D' U' S' A' B' m' s c' hq' hc' (.allI (.impI ?_))
  let Λ := lt (var 0) (Syn.shift m') :: Δ.map Fm.shift
  let j : PTm (k+2) := var 0
  let i := digit (Syn.shift m') (wordCode (Syn.shift m') (Syn.shift s)) j
  have hj : Λ ⊢[PRAAx] lt j (Syn.shift m') := Prf.hyp0
  have h'' : Λ ⊢[PRAAx] columnAddition (Syn.shift q') (Syn.shift D') (Syn.shift S')
      (Syn.shift A') (Syn.shift B') (Syn.shift m') (Syn.shift c') := by
    simpa only [Λ, Fm.shift, Syn.shift, subst_columnAddition] using h'.shift.wk
  exact column_addition_at _ _ _ _ _ _ _ i j h'' (digit_bound _ _ _ hj) hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantColumnLinearity
