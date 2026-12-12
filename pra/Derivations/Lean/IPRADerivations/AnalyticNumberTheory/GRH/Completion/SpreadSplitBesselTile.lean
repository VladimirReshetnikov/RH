import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeWeighted

/-! Build the class action from a class map P and one small matrix
M per source class. A row in class a reads only class P(a).
The coefficients of the small matrices need no normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tileValue (P M : PTm 2) (L z i j : PTm n) :=
  let a := quo i L
  sel (eqb (inst2 P a z) (quo j L)) (cell (inst2 M a z) (rem i L) (rem j L)) qzero

def tileBody (P M : PTm 2) : PTm 3 :=
  tileValue P M (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

def tiles (P M : PTm 2) (C L z : PTm n) :=
  GaussianRationalFiberVandermonde.table (tileBody P M) (C*L) (C*L) (pairT L z)

ipra_subst tileValue [sel]
ipra_subst tiles

theorem tile_value (P M : PTm 2) (C L z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (C*L)) (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] cell (tiles P M C L z) i j ≐ tileValue P M L z i j := by
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (tileBody P M) i j (pairT L z) ≐ _
  ipra_eval [tileBody,subst_tileValue]

theorem tile_row (P M : PTm 2) (C L z a t j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a C) (ht : Γ ⊢[PRAAx] lt t L) (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] cell (tiles P M C L z) (a*L+t) j ≐
      sel (eqb (inst2 P a z) (quo j L)) (cell (inst2 M a z) t (rem j L)) qzero := by
  refine (tile_value P M _ _ _ _ _ (Order.mul_add_lt_mul ha ht) hj).eqTrans ?_
  have qr := BlockSum.qr_block (i := a) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)) ht
  dsimp only [tileValue]
  ipra_rw [qr.andE₁,qr.andE₂] using [sel,subst_cell]

theorem tile_adjoint (P M : PTm 2) (C L z a t j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a C) (ht : Γ ⊢[PRAAx] lt t L) (hj : Γ ⊢[PRAAx] lt j (C*L))
    (h : Γ ⊢[PRAAx] inst2 P (quo j L) z ≐ a) :
    Γ ⊢[PRAAx] cell (adjoint (tiles P M C L z) (C*L) (C*L)) (a*L+t) j ≐
      cell (adjoint (inst2 M (quo j L) z) L L) t (rem j L) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)
  have qr := BlockSum.qr_block (i := a) pos ht
  have hi := Order.mul_add_lt_mul ha ht
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans (Prf.eqTrans (point_congr ?_)
    (adjoint_at _ _ _ _ _ (div_mod_at pos).andE₂ ht).eqSymm)
  exact (tile_value _ _ _ _ _ _ _ hj hi).eqTrans
    ((sel_one (eqb_of_eq (h.eqTrans qr.andE₁.eqSymm))).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) qr.andE₂))

#print axioms tile_row
#print axioms tile_adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
