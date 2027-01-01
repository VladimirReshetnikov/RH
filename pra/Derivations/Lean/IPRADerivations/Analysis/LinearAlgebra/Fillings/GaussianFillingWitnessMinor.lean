import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Core.Chain

/-! # A simultaneous unit minor for interlacing selectors

Take the identity with its final row replaced by ones. Selecting the
initial rows and optionally appending the final row gives a lower unit
triangular minor against the first columns. This works for all heights
at once, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at initial_in)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qzero_canonical)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarTriangularDeterminant (unit_triangular_det aboveZeros aboveRow diagonalOnes)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selection_in_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h H m i j : PTm n}

private def witnessBody : PTm 3 :=
  below (var 0) (var 2) (delta (var 0) (var 1)) qone

def witnessMatrix (m : PTm n) := table witnessBody (succ m) (succ m) m

ipra_subst witnessMatrix [subst_table]

theorem witnessMatrix_at (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (witnessMatrix m) i j ≐ below i m (delta i j) qone := by
  ipra_table hi hj [witnessBody,subst_below,subst_delta,subst_qone]

theorem witness_top (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (witnessMatrix m) i j ≐ delta i j :=
  (witnessMatrix_at (Order.lt_succ_of_le (le_of_lt hi)) hj).eqTrans (of_lt _ _ hi)

theorem witness_last (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (witnessMatrix m) m j ≐ qone :=
  (witnessMatrix_at (Order.lt_succ_of_le (le_refl m)) hj).eqTrans (of_le _ _ (le_refl _))

private theorem witness_minor_prefix (lo : Γ ⊢[PRAAx] le h H) (fit : Γ ⊢[PRAAx] le H m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] cell (minorTable (witnessMatrix m) (selector (initialRows h) h H m)
      (initialRows H) (succ m) H) i j ≐ delta i j := by
  have ih := lt_of_lt_of_le hi lo
  have valid := selection_in_at (selector_valid H (initial_in _ _ (le_trans lo fit)) (le_refl _)) ih
  exact ipra_chain [minor_at _ _ _ _ _ _ _ ih hj valid,
    recode_congr (cell_congr (.eqRefl _) ((selector_prefix _ _ lo hi).eqTrans (initial_at _ _ hi))
      (initial_at _ _ hj)),recode_congr (witness_top (lt_of_lt_of_le ih fit)
        (Order.lt_succ_of_le (le_trans (le_of_lt hj) fit))),recode_eq _ (delta_canonical _ _)]

private theorem witness_minor_last (last : Γ ⊢[PRAAx] lt h H) (fit : Γ ⊢[PRAAx] le H m) :
    Γ ⊢[PRAAx] cell (minorTable (witnessMatrix m) (selector (initialRows h) h H m)
      (initialRows H) (succ m) H) h h ≐ qone := by
  have valid := selection_in_at (selector_valid H (initial_in _ _ (le_trans (le_of_lt last) fit))
    (le_refl _)) last
  exact ipra_chain [minor_at _ _ _ _ _ _ _ last last valid,
    recode_congr (cell_congr (.eqRefl _) (selector_last _ _ last) (initial_at _ _ last)),
    recode_congr (witness_last (Order.lt_succ_of_le (le_trans (le_of_lt last) fit))),
    recode_eq _ qone_canonical]

theorem witness_minor_one (lo : Γ ⊢[PRAAx] le h H) (hi : Γ ⊢[PRAAx] le H (succ h))
    (fit : Γ ⊢[PRAAx] le H m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (witnessMatrix m) (selector (initialRows h) h H m)
      (initialRows H) (succ m) H) H ≐ qone := by
  refine unit_triangular_det _ _ (.orI₂ ?_) ?_
  · unfold aboveZeros aboveRow
    ipra_enter [hr,hj,above] with [lo,hi,fit] using [subst_minorTable,subst_selector,
      subst_initialRows,subst_witnessMatrix,subst_recode,subst_cell]
    have old := lt_of_lt_of_le above (Order.le_of_lt_succ (lt_of_lt_of_le hj hi))
    exact ipra_chain [recode_congr ((witness_minor_prefix lo fit old hj).eqTrans
      (delta_unequal _ _ (Common.ne_of_lt above))),recode_eq _ qzero_canonical]
  · unfold diagonalOnes
    ipra_enter [hr] with [lo,hi,fit] using [subst_minorTable,subst_selector,subst_initialRows,
      subst_witnessMatrix,subst_recode,subst_cell]
    refine Prf.eqTrans (recode_congr ?_) (recode_eq _ qone_canonical)
    ipra_cases Order.lt_succ_cases (lt_of_lt_of_le hr hi) as [old,last] with [lo,fit,hr]
    · exact (witness_minor_prefix lo fit old hr).eqTrans (delta_equal _ _ (.eqRefl _))
    · have drop := lt_congr last (.eqRefl _) hr
      exact (cell_congr (.eqRefl _) last last).eqTrans (witness_minor_last drop fit)

#print axioms subst_witnessMatrix
#print axioms witnessMatrix_at
#print axioms witness_top
#print axioms witness_last
#print axioms witness_minor_prefix
#print axioms witness_minor_last
#print axioms witness_minor_one

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
