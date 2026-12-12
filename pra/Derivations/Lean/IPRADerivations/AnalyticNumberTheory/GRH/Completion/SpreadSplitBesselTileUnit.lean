import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedFrame

/-! Reduce the full identity test to one isometry per class.
Only two columns in the same class need a local Gram identity. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalConjugation (point_zero point_congr)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadInducedAction (identity_at)
open GaussianRationalLagrangeCardinals (delta_unequal)
open SpreadOrthogonalProjector (product_canonical)
open SpreadNeighborRepeatedColumns (delta_inside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localUnits (M : PTm 2) (C L z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ isometry (inst2 M (var 0) (Syn.shift z)) (Syn.shift L))

ipra_subst localUnits [Syn.subst_shift,Syn.shift_subst]

theorem tile_identity (P M : PTm 2) (C L z i j a : PTm n)
    (hu : Γ ⊢[PRAAx] localUnits M C L z) (ha : Γ ⊢[PRAAx] lt a C)
    (hi : Γ ⊢[PRAAx] lt i (C*L)) (hj : Γ ⊢[PRAAx] lt j (C*L))
    (e : Γ ⊢[PRAAx] inst2 P a z ≐ quo j L) :
    Γ ⊢[PRAAx] cell (unitTable (C*L)) i j ≐ tileDot P M C L z i j a := by
  have hl := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hi)
  have s := SpreadRestriction.entry (Γ := Γ) (var 0) _ _ zero i j hi hj
  simp only [inst2,Syn.subst_var,Matrix.cons_val_zero] at s
  refine s.eqTrans (Prf.eqSymm ?_)
  ipra_cases (eq_or_ne (quo i L) (quo j L)) as [eq,ne] with [e,ha,hi,hj,hu,hl]
  · ipra_specialize hu at a as iso with [ha] using [localUnits,subst_isometry]
    have r := (div_mod_at (x := i) (Common.pos_of_one_le hl)).andE₂
    have t := (div_mod_at (x := j) (Common.pos_of_one_le hl)).andE₂
    exact (same_class _ _ _ _ _ _ _ _ ha hl hi hj (e.eqTrans eq.eqSymm) e).eqTrans
      ((recode_eq _ (product_canonical _ _ _ _ _ _ _ r t)).eqSymm.eqTrans
        ((identity_at _ _ _ _ iso r t).eqTrans (delta_inside hl eq)))
  · refine (other_class _ _ _ _ _ _ j _ ha hi (.impI ?_)).eqTrans (delta_unequal _ _ (.impI ?_)).eqSymm
    · exact ne.wk.impE (Prf.hyp0.eqSymm.eqTrans e.wk)
    exact ne.wk.impE (congrAp2 quoF Prf.hyp0 (.eqRefl _))

#print axioms tile_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
