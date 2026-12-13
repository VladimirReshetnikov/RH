import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralProduct

/-! Compute the Gaussian scalar product of two scaled coordinate columns. The Kronecker sum cancels exactly in all off-diagonal entries. -/

set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_mul point_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData deltaBody sum_delta_canonical delta_body_at scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadOrthogonalProjector (gram adjoint adjoint_at subst_adjoint)
open SpreadGramError (delta_star real_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (B M A i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift M) ⟶
  cell (Syn.shift B) (var 0) (Syn.shift i) ≐ qmul (naturalPoint (Syn.shift A)) (delta (var 0) (Syn.shift i)))
ipra_subst column [Syn.subst_shift,Syn.shift_subst]

theorem exact_gram (B M d A i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (h : Γ ⊢[PRAAx] le d M)
    (ei : Γ ⊢[PRAAx] column B M A i) (ej : Γ ⊢[PRAAx] column B M A j) :
    Γ ⊢[PRAAx] cell (gram B M d) i j ≐ qmul (naturalPoint (A*A)) (delta i j) := by
  have u := vector_at (Γ := Γ) (A*A) i j
  have e := sum_delta_canonical vector M i (pairT (A*A) j) (lt_of_lt_of_le hi h)
    (GaussianRationalHorner.canonical_congr u (qmul_canonical _ _))
  refine (right_map_cell (adjoint B M d) B d M d i j hi hj).eqTrans (Prf.eqTrans ?_ (e.eqTrans u))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi] using [subst_scalarData,subst_adjoint]
  ipra_scope t sh Δ shifting [B,M,d,A,i,j]
  exact scalar_at B' M' d' A' i' j' t ht hi (ei.allOpen.wk.impE ht) (ej.allOpen.wk.impE ht)

#print axioms exact_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
