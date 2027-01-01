import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianSummandLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFrameRows

/-! Reindex a Gaussian sum when the permutation and the two
summands have separate data. This allows the permutation
key to stay fixed while the row and column indices vary. -/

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
open SpreadClassPairing (liftBody lift_at)
open GaussianRationalPermutationSum (permutation_sum)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

private def first (t : PTm 2) : PTm 2 := inst2 t (var 0) (fstT (var 1))

private theorem first_at (t : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (first t) i (pairT x z) ≐ inst2 t i x := by
  ipra_eval! [first]

private theorem lift_range (f : PTm 2) (M x z : PTm n) (h : Γ ⊢[PRAAx] boundedRange f M z) :
    Γ ⊢[PRAAx] boundedRange (liftBody f) M (pairT x z) := by
  unfold boundedRange
  ipra_enter [hi]
  exact lt_congr (lift_at _ _ _ _).eqSymm (.eqRefl _) (h.allOpen.wk.impE hi)

private theorem lift_inverse (f g : PTm 2) (M x z : PTm n) (h : Γ ⊢[PRAAx] inverseLaw f g M z) :
    Γ ⊢[PRAAx] inverseLaw (liftBody f) (liftBody g) M (pairT x z) := by
  unfold inverseLaw
  ipra_enter [hi]
  exact (lift_at _ _ _ _).eqTrans
    ((congrInst2 g (lift_at _ _ _ _) (.eqRefl _)).eqTrans (h.allOpen.wk.impE hi))

theorem reindex (u v f g : PTm 2) (M x y z : PTm n) (h : Γ ⊢[PRAAx] contract f g M z)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 u (var 0) (Syn.shift x) ≐ inst2 v (inst2 f (var 0) (Syn.shift z)) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum u M x ≐ sum v M y := by
  unfold contract at h
  ipra_rcases h as ⟨hf,hg,hfg,hgf⟩
  have a := permutation_sum (first v) (liftBody f) (liftBody g) M (pairT y z)
    (lift_range _ _ _ _ hf) (lift_range _ _ _ _ hg)
    (lift_inverse _ _ _ _ _ hfg) (lift_inverse _ _ _ _ _ hgf)
  refine Prf.eqTrans ?_ (a.eqTrans ?_)
  · ipra_qsum_congr [hi]
    exact (e.allOpen.wk.impE hi).eqTrans
      ((first_at _ _ _ _).eqTrans (congrInst2 v (lift_at _ _ _ _) (.eqRefl _))).eqSymm
  · ipra_qsum_congr [_hi]
    exact first_at _ _ _ _

#print axioms reindex

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
