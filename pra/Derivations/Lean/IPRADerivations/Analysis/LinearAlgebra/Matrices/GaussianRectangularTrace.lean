import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionPairing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! # Trace of a product from one rectangular sum

A table f reads the factors X and W at (a,b) and (b,a).
Within each block, b varies first. Empty rectangles are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (tr diagonal_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalBlockSums (block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2}
  {X W A B x a b : PTm n}

def readsAt (f : PTm 2) (X W B x a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift B) ⟶ inst2 f (Syn.shift B * Syn.shift a + var 0) (Syn.shift x) ≐
    qmul (cell (Syn.shift X) (Syn.shift a) (var 0)) (cell (Syn.shift W) (var 0) (Syn.shift a)))
ipra_subst readsAt [Syn.shift_subst,Syn.subst_shift]

def reads (f : PTm 2) (X W A B x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift A) ⟶ readsAt f (Syn.shift X) (Syn.shift W)
    (Syn.shift B) (Syn.shift x) (var 0))
ipra_subst reads [Syn.shift_subst,Syn.subst_shift]

theorem reads_at (h : Γ ⊢[PRAAx] reads f X W A B x) (ha : Γ ⊢[PRAAx] lt a A)
    (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] inst2 f (B*a+b) x ≐ qmul (cell X a b) (cell W b a) := by
  ipra_elim h at a with [ha] using [reads] at b with [hb] using [readsAt]

theorem trace_of_rectangle (h : Γ ⊢[PRAAx] reads f X W A B x) :
    Γ ⊢[PRAAx] sum f (B*A) x ≐ tr (rightMap X W A B A) A := by
  refine (sum_blocks f B A x).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [ha] with [h] using [subst_rightMap]
  rw [diagonal_at]
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ ha ha).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hb] with [h,ha] using [subst_scalarData]
  exact (inst2_offB_pair _ _ _ _).eqTrans ((reads_at h ha hb).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms reads_at
#print axioms trace_of_rectangle

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
