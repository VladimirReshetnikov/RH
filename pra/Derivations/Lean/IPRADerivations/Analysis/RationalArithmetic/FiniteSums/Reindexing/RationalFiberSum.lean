import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleRaw
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers

/-! # Group rational weights along a finite map

Each input contributes at its own label. Exact equality of the
totals holds even for signed weights and noncanonical input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalFubini (column_entry)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (select select_zero select_one subst_select)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteFubini
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumSingle (supportedAt sum_single_raw)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag W : PTm 2} {N K x i j : PTm n}

def sendTo (tag W : PTm 2) : PTm 3 :=
  select (eqb (inst2 tag (var 1) (var 2)) (var 0)) scalarZero (inst2 W (var 1) (var 2))

theorem send_at (tag W : PTm 2) (j i x : PTm n) :
    inst3 (sendTo tag W) j i x =
      select (eqb (inst2 tag i x) j) scalarZero (inst2 W i x) := by
  change Syn.subst ![j,i,x] (sendTo tag W) = _
  simp only [sendTo,subst_select,subst_eqb,subst_inst2,subst_scalarZero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem send_miss (W : PTm 2) (ne : Γ ⊢[PRAAx] neg (j ≐ inst2 tag i x)) :
    Γ ⊢[PRAAx] inst3 (sendTo tag W) j i x ≐ scalarZero := by
  rw [send_at]
  exact select_zero _ _ _ (eqb_of_ne (Order.ne_symm ne))

theorem send_column (W : PTm 2) (hi : Γ ⊢[PRAAx] lt (inst2 tag i x) K) :
    Γ ⊢[PRAAx] rationalEq (column (sendTo tag W) i K x) (inst2 W i x) := by
  refine rationalEq_trans (sum_single_raw _ _ _ _ hi ?_) ?_
  · unfold supportedAt
    ipra_enter [_hj,ne] using [subst_inst2,subst_scalarZero]
    simpa only [GaussianRationalFubini.column_body_at] using
      (column_entry _ _ _ _).eqTrans (send_miss W ne)
  apply rationalEq_of_eq
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [send_at]
  exact select_one _ _ _ (eqb_of_eq (.eqRefl _))

def grouped (tag W : PTm 2) := rowSumBody (sendTo tag W)

theorem grouped_at (tag W : PTm 2) (j N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (grouped tag W) j (pairT N x) ≐ row (sendTo tag W) j N x :=
  row_sum_at _ _ _ _

theorem total (W : PTm 2) (h : Γ ⊢[PRAAx] covers tag N K x) :
    Γ ⊢[PRAAx] sum (grouped tag W) K (pairT N x) ≐ sum W N x := by
  refine (RationalFiniteFubini.fubini (sendTo tag W) K N x).eqTrans ?_
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hi] using [subst_rationalEq,subst_inst2]
  exact rationalEq_trans (rationalEq_of_eq (column_sum_at _ _ _ _)) (send_column W (h.allOpen.wk.impE hi))

#print axioms send_column
#print axioms total

end LeanProofs.IPRA.Analysis.RationalFiberSum
