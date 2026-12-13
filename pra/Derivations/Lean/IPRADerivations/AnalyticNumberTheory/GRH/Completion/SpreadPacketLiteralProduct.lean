import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralFold

/-! Compute the Gaussian scalar product of two scaled coordinate columns. The Kronecker sum cancels exactly in all off-diagonal entries. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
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

private theorem regroup (A x y : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (naturalPoint A) x) (qmul (naturalPoint A) y) ≐
      qmul x (qmul (naturalPoint (A*A)) y) := by
  unfold naturalPoint
  ipra_gauss_eq

def vector : PTm 2 :=
  qmul (naturalPoint (fstT (var 1))) (delta (var 0) (sndT (var 1)))

theorem vector_at (A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 vector i (pairT A j) ≐ qmul (naturalPoint A) (delta i j) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT A j] vector ≐ _
  simp only [vector,subst_qmul,subst_naturalPoint,subst_delta,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_qmul,subst_naturalPoint,subst_delta]

theorem product (A t i j : PTm n) :
    Γ ⊢[PRAAx] qmul (point (qmul (naturalPoint A) (delta t i)))
      (qmul (naturalPoint A) (delta t j)) ≐
      qmul (delta i t) (qmul (naturalPoint (A*A)) (delta t j)) :=
  (qmul_congr ((point_mul _ _).eqTrans (qmul_congr (real_natural _) (delta_star _ _))) (.eqRefl _)).eqTrans
    (regroup _ _ _)

theorem scalar_at (B M d A i j t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t M) (hi : Γ ⊢[PRAAx] lt i d)
    (x : Γ ⊢[PRAAx] cell B t i ≐ qmul (naturalPoint A) (delta t i))
    (y : Γ ⊢[PRAAx] cell B t j ≐ qmul (naturalPoint A) (delta t j)) :
    Γ ⊢[PRAAx] inst2 scalarBody t (scalarData (adjoint B M d) B i j) ≐
      inst2 (GaussianRationalMatrixFiniteSums.deltaBody vector) t (pairT i (pairT (A*A) j)) := by
  have a := (adjoint_at B M d t i ht hi).eqTrans (point_congr x)
  have b := (delta_body_at vector i t (pairT (A*A) j) (Γ := Γ)).eqTrans
    (qmul_congr (.eqRefl _) (vector_at (A*A) t j))
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr a y).eqTrans ((product A t i j).eqTrans b.eqSymm))

#print axioms vector_at
#print axioms product
#print axioms scalar_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
