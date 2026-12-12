import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameReindex

/-! Test stability on the generating columns. Once the
projection fixes their translates, it also fixes the
translates of every linear combination of those columns. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (range_at inverse_at)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at dual subst_dual)
open SpreadMatrixTrace (same subst_same row subst_row read chain flip post pre assoc star reverse_product)
open SpreadProjectionPairing (orthogonal of_frame)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

def contains (P A M N : PTm n) := same (rightMap P A M M N) A M N

def stable (f : PTm 2) (P A M N z : PTm n) := contains P (move f A M N z) M N

ipra_subst contains
ipra_subst stable

theorem replace_columns (P A B M N : PTm n) (e : Γ ⊢[PRAAx] same A B M N)
    (h : Γ ⊢[PRAAx] contains P B M N) : Γ ⊢[PRAAx] contains P A M N :=
  chain (pre P M e) (chain h (flip e))

theorem combinations (P A B M N K : PTm n) (h : Γ ⊢[PRAAx] contains P A M N) :
    Γ ⊢[PRAAx] contains P (rightMap A B M N K) M K :=
  chain (flip (assoc P A B M M N K)) (post B K h)

theorem stable_product (f : PTm 2) (P A B M N K z : PTm n)
    (hf : Γ ⊢[PRAAx] boundedRange f M z)
    (h : Γ ⊢[PRAAx] stable f P A M N z) :
    Γ ⊢[PRAAx] stable f P (rightMap A B M N K) M K z :=
  replace_columns _ _ _ _ _ (move_product f A B M N K z hf) (combinations _ _ _ _ _ _ h)

theorem stable_projection (f : PTm 2) (A M N z : PTm n)
    (hf : Γ ⊢[PRAAx] boundedRange f M z)
    (h : Γ ⊢[PRAAx] stable f (projector A M N) A M N z) :
    let P := projector A M N
    Γ ⊢[PRAAx] stable f P P M M z :=
  stable_product f _ A (dual A M N) M N M z hf h

theorem stable_of_coefficients (f : PTm 2) (A B M N z : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (e : Γ ⊢[PRAAx] same (move f A M N z) (rightMap A B M N N) M N) :
    Γ ⊢[PRAAx] stable f (projector A M N) A M N z := by
  refine replace_columns _ _ _ _ _ e ?_
  unfold contains same row
  ipra_enter [hi,hj] with [hA,ha] using [subst_cell,subst_rightMap,subst_projector,subst_shape,subst_rank]
  exact SpreadOrthogonalProjector.fixes _ _ _ _ _ _ _ hA ha hi hj

#print axioms stable_projection
#print axioms stable_of_coefficients

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
