import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianResidueDot
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PowerRelation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicProjector

/-! # Reducing an exact Ramanujan column identity

The first k columns are stored as Gaussian integer codes. When a column
of integer coordinates reproduces column j exactly, reading its entries
modulo q gives the scalar relation used by the power test. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianResidueDot
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianSignedScalar (signed_canonical)
open GRH.SpreadNeighborIntegral (integer)
open GRH.SpreadNeighborIntegralResidue (holds subst_holds)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D i j k X : PTm n}

theorem residue_column_holds (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i D)
    (e : Γ ⊢[PRAAx] X ≐ GaussianSignedScalar.signed
      (part true D (j + monus D i)) (part false D (j + monus D i))) :
    Γ ⊢[PRAAx] holds X q (inst2 residueColumn i (pairT j (pairT q D))) := by
  ipra_rw [residue_column_read] using [subst_holds]
  unfold ShiftedDivisors.modSub
  ipra_rw [rem_of_lt (Common.pos_of_one_le hD) hi,part_mod true hD,part_mod false hD]
    using [subst_holds,subst_part,subst_rem]
  exact GRH.SpreadNeighborIntegralResidue.read hq
    ((recode_congr e).eqTrans (recode_eq _ (signed_canonical _ _)))

theorem reproduces_row (A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift q)
        (inst2 residueColumn (Syn.shift i) (pairT (var 0) (Syn.shift (pairT q D))))))
    (ints : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      integer (cell (Syn.shift B) (var 0) (Syn.shift j))))
    (target : Γ ⊢[PRAAx] holds (cell (rightMap A B D k D) i j) q
      (inst2 residueColumn i (pairT j (pairT q D)))) :
    Γ ⊢[PRAAx] rem (inst2 (columnSum residueColumn matrixResidueColumn) i
      (pairT k (pairT (pairT q D) (pairT q (pairT B j))))) q ≐
      rem (inst2 residueColumn i (pairT j (pairT q D))) q := by
  refine holds_rem_eq ?_ target
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj] using [subst_holds]
  refine holds_column_sum residueColumn matrixResidueColumn A B k i j q i
    (pairT q D) (pairT q (pairT B j)) hq row ?_
  ipra_enter [hb] using [subst_pairT]
  exact holds_matrix_residue_column _ _ _ _ (ints.allOpen.wk.impE hb)

#print axioms residue_column_holds
#print axioms reproduces_row

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
