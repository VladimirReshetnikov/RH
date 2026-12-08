import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSignedScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionTriangularSolve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionBounds
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Foundations.LeastBoundedWitness

/-!
# The signed table supported on the pivot columns of a unitriangular table

`Pv` is a sequence of `N` column indices (the pivot columns) and `T` is a signed table with `N`
rows and `N` columns. `triangularInverse T Pv N L` is the signed table with `L` rows and `N`
columns whose row `c` is the row `s` of the solution of the triangular system of `T`
(`SourceCoefficientReductionTriangularSolve.solutionColumn`) if `c` is the pivot column `Pv[s]`,
and is zero if `c` is not a pivot column. It is a term in `T`, `Pv`, `N`, `L`.

This module proves the cell readbacks and the two facts that do not need the Gaussian table:

* `triangular_inverse_at`, `inverse_scalar_found`, `inverse_scalar_missing`: the cell `(c, j)` and
  its Gaussian scalar;
* `inverse_cell_le`, `inverse_cell_magnitude_le`, `triangular_inverse_code_lt`: if the cells of `T` strictly below the
  diagonal have magnitude at most `M`, both parts of every cell are at most `(M + 1) ^ (N - 1)`,
  and the code of the table is below
  `signedTableSearchBound L N ((M + 1) ^ (N - 1))`, the bound format of the certificate search.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionTriangularInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (mu_le accepted_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Search (mu search_found)
open LeanProofs.IPRA.Signum (sg)
open SourceCoefficientReductionBounds (table_lt_signed_bound)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts signed_zero)
open SourceCoefficientReductionTriangularSolve
  (solutionColumn subst_solutionColumn lowerBounded subst_lowerBounded solution_parts_le
    solution_magnitude_le_cap)
open TerminalSignedTableReading (signedTableSearchBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The position of a column in the pivot list -/

/-- The search test; the data is `pairT Pv c`. -/
def pivotMatch : PTm 2 := monus one (eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1)))

/-- The first position below `N` at which the pivot list has the column `c`, or `N`. -/
def pivotIndex (Pv N c : PTm n) : PTm n := mu pivotMatch N (pairT Pv c)

ipra_subst pivotIndex [subst_ap2, subst_pairT]

theorem pivot_match_at (Pv c s : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotMatch s (pairT Pv c) ≐ monus one (eqb (entry Pv s) c) := by
  simp only [pivotMatch, inst2, PTm.subst_monus, subst_eqb, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  ipra_congr (monus one (eqb (entry (var 0) (var 2)) (var 1)) : PTm 3)
    with [fst_pair Pv c, snd_pair Pv c, .eqRefl s]

theorem pivot_index_le (Pv N c : PTm n) : Γ ⊢[PRAAx] le (pivotIndex Pv N c) N := mu_le _ _

/-- A position found below `N` holds the column. -/
theorem pivot_index_hit (Pv N c : PTm n) (h : Γ ⊢[PRAAx] lt (pivotIndex Pv N c) N) :
    Γ ⊢[PRAAx] entry Pv (pivotIndex Pv N c) ≐ c :=
  Common.eq_of_eqb_compl_zero ((pivot_match_at Pv c _).eqSymm.eqTrans (accepted_of_lt h))

/-- A column that occurs in the pivot list below `N` is found. -/
theorem pivot_index_of_entry (Pv N c s : PTm n) (hs : Γ ⊢[PRAAx] lt s N)
    (e : Γ ⊢[PRAAx] entry Pv s ≐ c) : Γ ⊢[PRAAx] lt (pivotIndex Pv N c) N :=
  (search_found ((pivot_match_at Pv c s).eqTrans (Common.eqb_compl_zero_of_eq e)) hs).andE₁

/-- If the search fails, the column does not occur in the pivot list below `N`. -/
theorem pivot_index_miss (Pv N c s : PTm n) (h : Γ ⊢[PRAAx] pivotIndex Pv N c ≐ N)
    (hs : Γ ⊢[PRAAx] lt s N) : Γ ⊢[PRAAx] neg (entry Pv s ≐ c) :=
  .impI (lt_irrefl _ _ (lt_congr h.wk (.eqRefl _) (pivot_index_of_entry Pv N c s hs.wk Prf.hyp0)))

/-! ## The table -/

/-- The cell `(c, j)`: the entry of the solution column `j` at the position of `c` in the pivot
list, multiplied by the bit that says whether `c` was found. -/
def inverseCell (T Pv N c j : PTm n) : PTm n :=
  pairT (sg (monus N (pivotIndex Pv N c)) * fstT (entry (solutionColumn T N j) (pivotIndex Pv N c)))
    (sg (monus N (pivotIndex Pv N c)) * sndT (entry (solutionColumn T N j) (pivotIndex Pv N c)))

ipra_subst inverseCell [subst_pairT, sg, subst_ap1, subst_pivotIndex, subst_entry, subst_solutionColumn]

private def inverseBody : PTm 3 :=
  inverseCell (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

/-- The signed table with `L` rows and `N` columns supported on the pivot columns. -/
def triangularInverse (T Pv N L : PTm n) : PTm n := table inverseBody L N (pairT T (pairT Pv N))

ipra_subst triangularInverse [subst_table, subst_pairT]

private theorem inverse_body_at (T Pv N c j : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![c, j, pairT T (pairT Pv N)] inverseBody ≐ inverseCell T Pv N c j := by
  simp only [inverseBody, subst_inverseCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) T (pairT Pv N)
  change Γ ⊢[PRAAx] inverseCell (fstT (pairT T (pairT Pv N))) (fstT (sndT (pairT T (pairT Pv N))))
    (sndT (sndT (pairT T (pairT Pv N)))) c j ≐ inverseCell T Pv N c j
  ipra_congr (inverseCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair T (pairT Pv N), tail.fstE, tail.sndE, .eqRefl c, .eqRefl j] using [subst_inverseCell]

theorem triangular_inverse_at (T Pv N L c j : PTm n) (hc : Γ ⊢[PRAAx] lt c L) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (triangularInverse T Pv N L) c j ≐ inverseCell T Pv N c j :=
  (table_lookup inverseBody L N (pairT T (pairT Pv N)) c j hc hj).eqTrans (inverse_body_at T Pv N c j)

/-- At a pivot column the scalar of the cell is the scalar of the entry of the solution. -/
theorem inverse_scalar_found (T Pv N c j : PTm n) (h : Γ ⊢[PRAAx] lt (pivotIndex Pv N c) N) :
    Γ ⊢[PRAAx] signed (fstT (inverseCell T Pv N c j)) (sndT (inverseCell T Pv N c j)) ≐
      signed (fstT (entry (solutionColumn T N j) (pivotIndex Pv N c)))
        (sndT (entry (solutionColumn T N j) (pivotIndex Pv N c))) := by
  unfold inverseCell
  exact signed_congr_parts
    ((fst_pair _ _).eqTrans ((congrMul (sg_lt h) (.eqRefl _)).eqTrans (one_mul _)))
    ((snd_pair _ _).eqTrans ((congrMul (sg_lt h) (.eqRefl _)).eqTrans (one_mul _)))

/-- Off the pivot columns the scalar of the cell is the Gaussian zero. -/
theorem inverse_scalar_missing (T Pv N c j : PTm n) (h : Γ ⊢[PRAAx] pivotIndex Pv N c ≐ N) :
    Γ ⊢[PRAAx] signed (fstT (inverseCell T Pv N c j)) (sndT (inverseCell T Pv N c j)) ≐ qzero := by
  have off : Γ ⊢[PRAAx] sg (monus N (pivotIndex Pv N c)) ≐ zero :=
    sg_le (le_congr (.eqRefl _) h.eqSymm (le_refl N))
  unfold inverseCell
  exact (signed_congr_parts
    ((fst_pair _ _).eqTrans ((congrMul off (.eqRefl _)).eqTrans (zero_mul _)))
    ((snd_pair _ _).eqTrans ((congrMul off (.eqRefl _)).eqTrans (zero_mul _)))).eqTrans signed_zero

/-! ## The size of the table -/

/-- Every cell is at most the pair of the entry cap `(M + 1) ^ (N - 1)` with itself. -/
theorem inverse_cell_le (T Pv N M c j : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M) :
    Γ ⊢[PRAAx] le (inverseCell T Pv N c j) (pairT (pw (succ M) (pred N)) (pw (succ M) (pred N))) := by
  unfold inverseCell
  refine .orE (lt_or_eq_of_le (pivot_index_le (Γ := Γ) Pv N c)) ?_ ?_
  · have parts := solution_parts_le T N j M (pivotIndex Pv N c) hb.wk Prf.hyp0
    have on := sg_lt (Prf.hyp0 : lt (pivotIndex Pv N c) N :: Γ ⊢[PRAAx] lt (pivotIndex Pv N c) N)
    exact pairT_mono
      (le_congr ((congrMul on (.eqRefl _)).eqTrans (one_mul _)).eqSymm (.eqRefl _) parts.andE₁)
      (le_congr ((congrMul on (.eqRefl _)).eqTrans (one_mul _)).eqSymm (.eqRefl _) parts.andE₂)
  · have off : (pivotIndex Pv N c ≐ N) :: Γ ⊢[PRAAx] sg (monus N (pivotIndex Pv N c)) ≐ zero :=
      sg_le (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl N))
    exact pairT_mono
      (le_congr ((congrMul off (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _))
      (le_congr ((congrMul off (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _))

/-- Every cell has magnitude at most `(M + 1) ^ (N - 1)`. -/
theorem inverse_cell_magnitude_le (T Pv N M c j : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M) :
    Γ ⊢[PRAAx] le (fstT (inverseCell T Pv N c j) + sndT (inverseCell T Pv N c j)) (pw (succ M) (pred N)) := by
  unfold inverseCell
  refine le_congr (congrAdd (fst_pair _ _) (snd_pair _ _)).eqSymm (.eqRefl _) ?_
  refine .orE (lt_or_eq_of_le (pivot_index_le (Γ := Γ) Pv N c)) ?_ ?_
  · have size := solution_magnitude_le_cap T N j M (pivotIndex Pv N c) hb.wk Prf.hyp0
    have on := sg_lt (Prf.hyp0 : lt (pivotIndex Pv N c) N :: Γ ⊢[PRAAx] lt (pivotIndex Pv N c) N)
    exact le_congr (congrAdd ((congrMul on (.eqRefl _)).eqTrans (one_mul _))
      ((congrMul on (.eqRefl _)).eqTrans (one_mul _))).eqSymm (.eqRefl _) size
  · have off : (pivotIndex Pv N c ≐ N) :: Γ ⊢[PRAAx] sg (monus N (pivotIndex Pv N c)) ≐ zero :=
      sg_le (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl N))
    exact le_congr ((congrAdd ((congrMul off (.eqRefl _)).eqTrans (zero_mul _))
      ((congrMul off (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _)).eqSymm (.eqRefl _) (zero_le _)

/-- The code of the table is below the bound that the certificate search uses for a signed table
with `L` rows, `N` columns and any entry cap that is at least `(M + 1) ^ (N - 1)`. -/
theorem triangular_inverse_code_lt_cap (T Pv N L M cap : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M)
    (hcap : Γ ⊢[PRAAx] le (pw (succ M) (pred N)) cap) :
    Γ ⊢[PRAAx] lt (triangularInverse T Pv N L) (signedTableSearchBound L N cap) := by
  refine table_lt_signed_bound inverseBody L N (pairT T (pairT Pv N)) cap ?_
  let Δ : List (Fm PTm (n + 1 + 1)) :=
    lt (var 0) (Syn.shift (Syn.shift N)) :: (lt (var 0) (Syn.shift L) :: Γ.map Fm.shift).map Fm.shift
  have hb' : Δ ⊢[PRAAx] lowerBounded (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift N))
      (Syn.shift (Syn.shift M)) := by
    simpa only [Δ, List.map_cons, Fm.shift, Syn.shift, subst_lowerBounded] using hb.shift.shift.wk.wk
  have hcap' : Δ ⊢[PRAAx] le (pw (succ (Syn.shift (Syn.shift M))) (pred (Syn.shift (Syn.shift N))))
      (Syn.shift (Syn.shift cap)) := by
    simpa only [Δ, List.map_cons, Fm.shift, Syn.shift, subst_le, pw, subst_ap2, PTm.subst_pred,
      ConciseIPRA.PTm.subst_succ] using hcap.shift.shift.wk.wk
  have small := le_trans (inverse_cell_le (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift Pv))
    (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M)) (var 1) (var 0) hb') (pairT_mono hcap' hcap')
  simpa only [Δ, Syn.shift, subst_pairT] using
    le_congr (inverse_body_at _ _ _ _ _).eqSymm (.eqRefl _) small

/-- The code of the table is below the bound that the certificate search uses for a signed table
with `L` rows, `N` columns and entry cap `(M + 1) ^ (N - 1)`. -/
theorem triangular_inverse_code_lt (T Pv N L M : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M) :
    Γ ⊢[PRAAx] lt (triangularInverse T Pv N L)
      (signedTableSearchBound L N (pw (succ M) (pred N))) :=
  triangular_inverse_code_lt_cap T Pv N L M _ hb (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionTriangularInverse
