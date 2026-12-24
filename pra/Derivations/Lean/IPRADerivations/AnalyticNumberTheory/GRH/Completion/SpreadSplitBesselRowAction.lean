import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPermutationSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianIsometryPairing

/-! A permutation action on the row addresses gives a unitary
representation on the full table of errors. The direction
of the product follows from the row convention. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalConjugation (point_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion orthonormal)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (same subst_same read post pre chain flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadIsometryPairing (identity_of_same)
open SpreadClassPairing (combination combination_at subst_combination)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianScalarColumnSelection (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionRow (f inv : PTm 2) (G B z u g : PTm n) : Fm PTm n :=
  contract f inv B (pairT g u) ⋏
  .all (lt (var 0) (Syn.shift G) ⟶
    let k := inst2 multiplyLeft (var 0) (pairT (Syn.shift g) (Syn.shift z))
    successive f (Syn.shift B) (pairT (Syn.shift g) (Syn.shift u))
      (pairT (var 0) (Syn.shift u)) (pairT k (Syn.shift u)))

def rowAction (f inv : PTm 2) (G B z u : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    actionRow f inv (Syn.shift G) (Syn.shift B) (Syn.shift z) (Syn.shift u) (var 0))

ipra_subst actionRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst rowAction [Syn.subst_shift,Syn.shift_subst]

theorem row_action_at {f inv : PTm 2} {G B z u g : PTm n}
    (h : Γ ⊢[PRAAx] rowAction f inv G B z u) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] actionRow f inv G B z u g := by
  ipra_elim h at g with [hg] using [rowAction,subst_actionRow]

theorem operator_product (f inv : PTm 2) (B u g k t : PTm n)
    (h : Γ ⊢[PRAAx] contract f inv B (pairT g u))
    (hs : Γ ⊢[PRAAx] successive f B (pairT g u) (pairT k u) (pairT t u)) :
    let D := operators f
    let b := pairT B u
    Γ ⊢[PRAAx] same (inst2 D t b) (rightMap (inst2 D g b) (inst2 D k b) B B B) B B := by
  dsimp only
  ipra_rw [operator_at f t B u,operator_at f g B u,operator_at f k B u] using [subst_same,subst_rightMap]
  exact selector_product _ _ _ _ _ _ h hs

theorem row_unitary (f inv : PTm 2) (G B z u : PTm n)
    (h : Γ ⊢[PRAAx] rowAction f inv G B z u) :
    Γ ⊢[PRAAx] unitary (operators f) G B z (pairT B u) := by
  unfold unitary
  ipra_enter [hg] with [h] using [subst_unitaryRow,subst_rowAction]
  have a := row_action_at h hg
  refine .andI ?_ ?_
  · ipra_rw [operator_at f (var 0) (Syn.shift B) (Syn.shift u)] using [subst_isometry]
    exact selector_isometry _ _ _ _ a.andE₁
  · ipra_enter [hk] with [a] using [subst_actionRow,subst_rightMap,subst_same]
    refine operator_product _ _ _ _ _ _ _ a.andE₁ ?_
    have e := a.andE₂
    ipra_elim e at (var 0) with [hk] using [subst_successive]

#print axioms row_unitary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
