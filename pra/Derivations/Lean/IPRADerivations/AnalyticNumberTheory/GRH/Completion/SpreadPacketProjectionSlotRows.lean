import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionCompression

/-! A selected row has precisely the squared norm of the corresponding original row. Reading its slot number uses the class quotient before the change of width. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at)
open SpreadMatrixCompression (rowGram)
open SpreadRestriction (select subst_select select_at image)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kept (Z D K C d : PTm n) :=
  rightMap (select scatter (D*C) (K*C) (pairT D K)) Z (D*C) (K*C) d
ipra_subst kept

theorem scatter_slot (D K c j : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] inst2 scatter (D*c+j) (pairT D K) ≐ K*c+j := by
  have b := BlockSum.qr_block (i := c) (Common.pos_of_one_le hd) hj
  refine (scatter_at _ _ _).eqTrans ?_
  ipra_rw [mul_comm D c,b.andE₁,b.andE₂] using [quo,rem,subst_ap2]
  exact congrAdd (mul_comm _ _) (.eqRefl _)

theorem kept_entry (Z D K C d i j : PTm n)
    (v : Γ ⊢[PRAAx] canonicalCells Z (K*C) d)
    (hi : Γ ⊢[PRAAx] lt i (D*C)) (hj : Γ ⊢[PRAAx] lt j d)
    (x : Γ ⊢[PRAAx] lt (inst2 scatter i (pairT D K)) (K*C)) :
    Γ ⊢[PRAAx] cell (kept Z D K C d) i j ≐ cell Z (inst2 scatter i (pairT D K)) j :=
  (select_at _ _ _ _ _ _ _ _ hi hj x).eqTrans (recode_eq _ (canonical_at v x hj))

theorem kept_row (Z D K C d i : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (v : Γ ⊢[PRAAx] canonicalCells Z (K*C) d) (hi : Γ ⊢[PRAAx] lt i (D*C)) :
    let s := inst2 scatter i (pairT D K)
    Γ ⊢[PRAAx] cell (rowGram (kept Z D K C d) (D*C) d) i i ≐ cell (rowGram Z (K*C) d) s s := by
  intro s
  have x := (image _ _ _ _ _ _ (slots D K C hd h) hi).andE₁
  refine (right_map_cell _ _ _ _ _ _ _ hi hi).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ x x).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [v,hi,x] using [subst_kept,subst_scalarData,subst_adjoint,subst_canonicalCells,subst_inst2]
  have a := kept_entry _ _ _ _ _ _ _ v hi hj x
  have b := (adjoint_at _ _ _ _ _ hi hj).eqTrans
    ((point_congr a).eqTrans (adjoint_at _ _ _ _ _ x hj).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr a b).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms scatter_slot
#print axioms kept_entry
#print axioms kept_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
