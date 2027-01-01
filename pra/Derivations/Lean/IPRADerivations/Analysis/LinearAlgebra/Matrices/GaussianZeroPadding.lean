import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullbackAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.SequenceEntries

/-! # Zero padding a Gaussian matrix

The total sequence decoder repeats the last entry past the end.
One extra zero row and column suffice for every larger ambient size. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianZeroPadding

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_at_end entry_congr)
open LeanProofs.IPRA.Foundations.Table (table subst_table cell subst_cell table_length table_row_length)
open GaussianRationalConjugation (point_congr)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r s i j : PTm n}

private def body : PTm 3 :=
  let r := sndT (var 2)
  below (var 0) r (below (var 1) r (cell (fstT (var 2)) (var 0) (var 1)) qzero) qzero

def pad (A r : PTm n) := table body (succ r) (succ r) (pairT A r)

ipra_subst pad

private theorem lookup (A : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ r))
    (hj : Γ ⊢[PRAAx] lt j (succ r)) :
    Γ ⊢[PRAAx] cell (pad A r) i j ≐ below i r (below j r (cell A i j) qzero) qzero := by
  ipra_table hi hj [body,subst_cell,subst_below,subst_qzero]

theorem pad_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (pad A r) i j ≐ cell A i j :=
  ipra_chain [lookup A (Order.lt_succ_of_le (le_of_lt hi)) (Order.lt_succ_of_le (le_of_lt hj)),
    of_lt _ _ hi,of_lt _ _ hj]

private theorem past {U : PTm n} (len : Γ ⊢[PRAAx] length U ≐ succ r) (h : Γ ⊢[PRAAx] le r i) :
    Γ ⊢[PRAAx] entry U i ≐ entry U r :=
  entry_at_end (le_congr len.eqSymm (.eqRefl _) (Order.succ_le_succ h))
    (le_congr len.eqSymm (.eqRefl _) (le_refl _))

theorem pad_row (A j : PTm n) (hi : Γ ⊢[PRAAx] le r i) :
    Γ ⊢[PRAAx] cell (pad A r) i j ≐ qzero := by
  have last : Γ ⊢[PRAAx] lt r (succ r) := Order.lt_succ_of_le (le_refl r)
  refine (entry_congr (past (table_length body _ (succ r) (pairT A r)) hi) (.eqRefl j)).eqTrans ?_
  ipra_cases lt_or_le j r as [lt,ge] with [last]
  · exact (lookup A last (Order.lt_succ_of_le (le_of_lt lt))).eqTrans (of_le _ _ (le_refl r))
  · exact ipra_chain [past (table_row_length body _ _ (pairT A r) r last) ge,
      lookup A last last,of_le _ _ (le_refl r)]

theorem pad_column (A i : PTm n) (hj : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (pad A r) i j ≐ qzero := by
  ipra_cases lt_or_le i r as [lt,ge] with [hj]
  · have hr := Order.lt_succ_of_le (le_of_lt lt)
    exact ipra_chain [past (table_row_length body _ _ (pairT A r) i hr) hj,
      lookup A hr (Order.lt_succ_of_le (le_refl r)),of_lt _ _ lt,of_le _ _ (le_refl r)]
  · exact pad_row A j ge

theorem gram_pad (A : PTm n) (h : Γ ⊢[PRAAx] le r s)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (gram (pad A r) s s) i j ≐ cell (gram A r r) i j := by
  let T := adjoint (pad A r) s s
  have hs := lt_of_lt_of_le hi h
  have cut : Γ ⊢[PRAAx] scalarDot T (pad A r) s i j ≐ scalarDot T (pad A r) r i j := by
    ipra_qsum_cut from h [_hk,ge] using [T,scalarDot,subst_scalarData,subst_adjoint,subst_pad]
    exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) (pad_row _ _ ge),qmul_zero_right _]
  refine ipra_chain [right_map_cell T (pad A r) s s s i j hs (lt_of_lt_of_le hj h),
    cut,?_,← right_map_cell (adjoint A r r) A r r r i j hi hj]
  ipra_qsum_congr [hk] with [hi,hj,h,hs] using [T,scalarDot,subst_scalarData,subst_adjoint,subst_pad]
  have e := ipra_chain [adjoint_at _ _ _ _ _ (lt_of_lt_of_le hk h) hs,
    point_congr (pad_at (Syn.shift A) hk hi),← adjoint_at _ _ _ _ _ hk hi]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr e (pad_at _ hk hj),← scalar_body_at _ _ _ _ _]

#print axioms subst_pad
#print axioms lookup
#print axioms pad_at
#print axioms past
#print axioms pad_row
#print axioms pad_column
#print axioms gram_pad

end LeanProofs.IPRA.Analysis.GaussianZeroPadding
