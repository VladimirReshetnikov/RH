import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.Chain

/-! # Reading one column through a matrix product

An equality on one column propagates through left multiplication.
The buffers on the two sides can have different widths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadMatrixTrace (same read)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C j Z m k W Y i : PTm n}

def column (C j Z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift C) (var 0) (Syn.shift j) ≐ cell (Syn.shift Z) (var 0) zero)

ipra_subst column [subst_cell]

theorem at_row (h : Γ ⊢[PRAAx] column C j Z m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell C i j ≐ cell Z i zero := by
  ipra_elim h at i with [hi] using [column,subst_cell]

theorem product (B r : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (h : Γ ⊢[PRAAx] column C j Z m) :
    Γ ⊢[PRAAx] column (rightMap B C r m k) j (rightMap B Z r m one) r := by
  unfold column
  ipra_enter [hi] with [hj,h] using [subst_cell,subst_rightMap,subst_column]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  ipra_qsum_congr [he] with [h] using [scalarDot,subst_scalarData,subst_column]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) (at_row h he),
    ← scalar_body_at _ _ _ _ _]

theorem compare (hi : Γ ⊢[PRAAx] lt i m) (left : Γ ⊢[PRAAx] column C j Z m)
    (right : Γ ⊢[PRAAx] column W j Y m) (h : Γ ⊢[PRAAx] same Z Y m one) :
    Γ ⊢[PRAAx] cell C i j ≐ cell W i j :=
  ipra_chain [at_row left hi,read h hi (le_refl one),← at_row right hi]

#print axioms subst_column
#print axioms at_row
#print axioms product
#print axioms compare

end LeanProofs.IPRA.Analysis.GaussianMatrixColumn
