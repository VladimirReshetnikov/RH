import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# The column-raising derivations kill the polynomial of a coloured filling

Let `F` be a filling with `D` columns that is coloured by the row lists `Rw`, the row colours `Rc`,
the column colours `κs` and the row count `q`
(`SourceCoefficientReductionSemiFillingSplits.colouredFilling`), and let the heights of its columns
add up to at most `T`. At the radix `succ T`, for every colour `τ`, every column ordinal `k` and every
prefix `d ≤ D`, the column-raising derivation `E^τ_k` over the rows below `q` kills the polynomial of
the first `d` columns:

    rowVanishes (columnDerived (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) (succ T) Rc τ k q)
      (fillingHorizon F (succ T) d)

(`column_raising_kills_filling`). This is condition (R) of the class of
`SourceCoefficientReductionSemiEuler` for the filling polynomial. The statement is unconditional,
for arbitrary terms in an arbitrary context.

The proof is an induction on `d` for a bounded formula
(`Foundations.BoundedSyntaxInduction.induction_of_formula`). The polynomial of no columns is the
constant one, whose only coefficient has degree zero and digit zero (`empty_prefix_killed`). The
step is `SourceCoefficientReductionSemiFold.column_raising_kills_fold_step` with the digit
hypothesis from `SourceCoefficientReductionSemiFillingSplits.fold_splits_of_layout` and the minor of
the next column from `SourceCoefficientReductionSemiMinor.column_raising_kills_column`.

`column_shift_exact` records that the shift `b ^ pairT a (k + 1) - b ^ pairT a k` of the
column-raising derivation is the difference of the two degrees at a positive radix, because
`pairT a k ≤ pairT a (k + 1)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiFilling

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionSemiColumn
  (rowVanishes columnDerived columnData subst_columnData colourBody labelBody shift_body_at)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData subst_raisingData raisingBody raising_body_at raisingSum derivedRow subst_derivedRow
    derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (digitScalar digit_congr eulerCoefficient)
open SourceCoefficientReductionSemiFillingSplits
  (colouredFilling subst_colouredFilling coloured_column_at heightSum subst_heightSum column_height_le
    fold_splits_of_layout)
open SourceCoefficientReductionSemiFold (column_raising_kills_fold_step)
open SourceCoefficientReductionSemiLowAddress (label_powers_ordered)
open SourceCoefficientReductionSemiMinor (column_raising_kills_column)
open SourceCoefficientReductionSignedScalar (signed_congr_parts signed_zero)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon empty_filling_supported_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

ipra_subst columnDerived [subst_derivedRow, subst_columnData]

/-! ## The shift of the degree -/

/-- At a positive radix the shift of the row `a` of the column-raising derivation is the difference
of the degrees of the variables `x_{a,k+1}` and `x_{a,k}`. -/
theorem column_shift_exact (b Rc τ k a : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] pw b (pairT a k) + inst2 shiftBody a (columnData b Rc τ k) ≐ pw b (pairT a (succ k)) :=
  (congrAdd (.eqRefl _) (shift_body_at b Rc τ k a)).eqTrans
    (eq_add_of_le (label_powers_ordered b a k hb)).eqSymm

/-! ## The polynomial of no columns -/

private theorem empty_euler_zero (F b l x : PTm n) :
    Γ ⊢[PRAAx] eulerCoefficient (fillingPolynomial F b zero) (fillingHorizon F b zero) b l x ≐ qzero := by
  unfold eulerCoefficient
  refine .orE (eq_or_ne (exponentCoefficient (fillingPolynomial F b zero) (fillingHorizon F b zero) x) qzero)
    ?_ ?_
  · exact (qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)
  · have hx : neg (exponentCoefficient (fillingPolynomial F b zero) (fillingHorizon F b zero) x ≐ qzero) :: Γ
        ⊢[PRAAx] x ≐ zero := empty_filling_supported_degree F b x Prf.hyp0
    have digit : neg (exponentCoefficient (fillingPolynomial F b zero) (fillingHorizon F b zero) x ≐ qzero) :: Γ
        ⊢[PRAAx] rem (quo x (pw b l)) b ≐ zero :=
      (digit_congr b l hx).eqTrans ((congrAp2 remF (quo_zero (pw b l)) (.eqRefl b)).eqTrans (rem_zero b))
    exact (qmul_congr ((signed_congr_parts digit (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans
      (qmul_zero_left _)

private theorem empty_raising_term (cB lB dB : PTm 2) (F b y e a : PTm n) :
    Γ ⊢[PRAAx] raisingTerm cB lB dB (fillingPolynomial F b zero) (fillingHorizon F b zero) b y e a ≐ qzero := by
  unfold raisingTerm
  exact (qmul_congr (.eqRefl _) (empty_euler_zero F b _ _)).eqTrans (qmul_zero_right _)

/-- Every coefficient of a finite sum of derivations applied to the polynomial of no columns is
zero. -/
theorem empty_prefix_killed (cB lB dB : PTm 2) (F b y K e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient
      (derivedRow cB lB dB (fillingPolynomial F b zero) (fillingHorizon F b zero) b y K)
      (fillingHorizon F b zero) e ≐ qzero := by
  refine (derived_row_coefficient cB lB dB _ _ b y K e).eqTrans (sum_zero_of_terms _ _ _ ?_)
  unfold zeroTerms
  ipra_enter [ha] using [subst_raisingData, subst_fillingPolynomial, subst_fillingHorizon,
    ConciseIPRA.PTm.subst_zero]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans (empty_raising_term cB lB dB _ _ _ _ (var 0))

/-! ## The invariant -/

/-- Every coefficient of the buffer `X` of horizon `N` at a degree below `H` is zero. -/
def vanishesBelow (X N H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift H) ⟶ exponentCoefficient (Syn.shift X) (Syn.shift N) (var 0) ≐ qzero)

ipra_subst vanishesBelow [subst_up_shift', subst_lt, subst_exponentCoefficient, subst_qzero]

theorem vanishes_below_succ (X N : PTm n) : vanishesBelow X N (succ N) = rowVanishes X N := by
  simp only [vanishesBelow, rowVanishes, Syn.shift, ConciseIPRA.PTm.subst_succ]

/-- The invariant at the prefix `d`: if `d ≤ D`, the column-raising derivation kills the polynomial
of the first `d` columns. -/
def raisedInvariant (F T Rc τ k q D d : PTm n) : Fm PTm n :=
  le d D ⟶
    vanishesBelow (columnDerived (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) (succ T) Rc τ k q)
      (fillingHorizon F (succ T) d) (succ (fillingHorizon F (succ T) d))

ipra_subst raisedInvariant [subst_le, subst_vanishesBelow, subst_columnDerived, subst_fillingPolynomial,
  subst_fillingHorizon, ConciseIPRA.PTm.subst_succ]

private def invariantSyntax (F T Rc τ k q D d : PTm n) : BFm n :=
  .imp (.le d D)
    (.all (succ (fillingHorizon F (succ T) d))
      (.eq (exponentCoefficient
        (Syn.shift (columnDerived (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) (succ T) Rc τ k q))
        (Syn.shift (fillingHorizon F (succ T) d)) (var 0)) qzero))

private theorem invariant_formula (F T Rc τ k q D d : PTm n) :
    formula (invariantSyntax F T Rc τ k q D d) = raisedInvariant F T Rc τ k q D d := rfl

private theorem base_invariant (F T Rc τ k q D : PTm n) : Γ ⊢[PRAAx] raisedInvariant F T Rc τ k q D zero := by
  unfold raisedInvariant vanishesBelow
  refine .impI ?_
  ipra_enter [he] using [subst_columnDerived, subst_fillingPolynomial, subst_fillingHorizon,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact empty_prefix_killed colourBody labelBody shiftBody _ _ _ _ (var 0)

private theorem radix_positive (T : PTm n) : Γ ⊢[PRAAx] succ T ≐ succ (pred (succ T)) :=
  congrSucc (pred_succ T).eqSymm

private theorem next_invariant (F Rw Rc κs q D T τ k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (ih : Γ ⊢[PRAAx] raisedInvariant F T Rc τ k q D d) : Γ ⊢[PRAAx] raisedInvariant F T Rc τ k q D (succ d) := by
  unfold raisedInvariant
  refine .impI ?_
  have hd : le (succ d) D :: Γ ⊢[PRAAx] lt d D := Prf.hyp0
  have prev : le (succ d) D :: Γ ⊢[PRAAx] rowVanishes
      (columnDerived (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) (succ T) Rc τ k q)
      (fillingHorizon F (succ T) d) := by
    rw [← vanishes_below_succ]
    exact Prf.impE ih.wk (le_of_lt hd)
  have col := coloured_column_at F Rw Rc κs q D d layout.wk hd
  have minor := column_raising_kills_column (entry F d) (entry Rw d) T Rc τ (entry κs d) k q col.andE₁
    (column_height_le F D T d heights.wk hd) col.andE₂
  rw [vanishes_below_succ]
  exact column_raising_kills_fold_step F (succ T) d Rc τ k q (radix_positive T)
    (fold_splits_of_layout F Rw Rc κs q D T τ k d layout.wk heights.wk hd) prev minor

/-- The invariant holds at every prefix of the columns. -/
theorem invariant_holds (F Rw Rc κs q D T τ k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T) :
    Γ ⊢[PRAAx] raisedInvariant F T Rc τ k q D d := by
  let P := raisedInvariant (Syn.shift F) (Syn.shift T) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q)
    (Syn.shift D) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_raisedInvariant, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      base_invariant F T Rc τ k q D
  have layout' : P :: Γ.map Fm.shift ⊢[PRAAx] colouredFilling (Syn.shift F) (Syn.shift Rw) (Syn.shift Rc)
      (Syn.shift κs) (Syn.shift q) (Syn.shift D) := by
    simpa only [Fm.shift, Syn.shift, subst_colouredFilling] using layout.shift.wk
  have heights' : P :: Γ.map Fm.shift ⊢[PRAAx] le (heightSum (Syn.shift F) (Syn.shift D)) (Syn.shift T) := by
    simpa only [Fm.shift, Syn.shift, subst_le, subst_heightSum] using heights.shift.wk
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_raisedInvariant, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      next_invariant (Syn.shift F) (Syn.shift Rw) (Syn.shift Rc) (Syn.shift κs) (Syn.shift q) (Syn.shift D)
        (Syn.shift T) (Syn.shift τ) (Syn.shift k) (var 0) layout' heights'
        (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (invariant_formula (Syn.shift F) (Syn.shift T) (Syn.shift Rc) (Syn.shift τ)
    (Syn.shift k) (Syn.shift q) (Syn.shift D) (var 0)) h0 hs
  rw [invariant_formula] at all
  ipra_elim all at d

/-! ## The statement -/

/-- For a coloured filling whose heights add up to at most `T`, at the radix `succ T`: the
column-raising derivation of every colour `τ` and every column `k`, over the rows below `q`, kills
the polynomial of the first `d ≤ D` columns. -/
theorem column_raising_kills_filling (F Rw Rc κs q D T τ k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) (succ T) Rc τ k q)
      (fillingHorizon F (succ T) d) := by
  rw [← vanishes_below_succ]
  exact Prf.impE (invariant_holds F Rw Rc κs q D T τ k d layout heights) hd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiFilling
