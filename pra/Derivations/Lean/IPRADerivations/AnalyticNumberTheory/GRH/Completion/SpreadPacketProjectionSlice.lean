import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionReflectionAction

/-! Restrict an equivariant matrix to the same slots in each class. For a reflection this produces an explicit rectangular rational matrix with orthonormal rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianScalarColumnSelection (cell_congr)
open SpreadPacketAction (lift lift_inverse invariant_at subst_invariant)
open SpreadRestriction (select subst_select select_at image inclusion subst_inclusion orthonormal)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadCoisometryComposition (coisometry_comp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slice (R D K C : PTm n) :=
  rightMap (select scatter (D*C) (K*C) (pairT D K)) R (D*C) (K*C) (K*C)
ipra_subst slice

theorem slice_shape (R D K C : PTm n) :
    Γ ⊢[PRAAx] shape (slice R D K C) (D*C) (K*C) := right_map_shape _ _ _ _ _

theorem slice_rows (P D K C : PTm n) (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (o : Γ ⊢[PRAAx] orthogonal P (K*C)) :
    Γ ⊢[PRAAx] coisometry (slice (reflection P (K*C)) D K C) (D*C) (K*C) :=
  coisometry_comp (orthonormal _ _ _ _ _ (slots D K C hd h)) (reflection_rows _ _ o)

theorem slice_equivariant (r s : PTm 2) (R D K C z i j : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (a : Γ ⊢[PRAAx] inclusion r s C C z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant (lift r) R (K*C) (pairT K z))
    (hi : Γ ⊢[PRAAx] lt i (D*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) :
    Γ ⊢[PRAAx] cell (slice R D K C) (inst2 (lift r) i (pairT D z)) (inst2 (lift r) j (pairT K z)) ≐
      cell (slice R D K C) i j := by
  have b := slots D K C hd h
  have u := (image _ _ _ _ _ _ (lift_inverse r s D C z hd a) hi).andE₁
  have v := (image _ _ _ _ _ _ (lift_inverse r s K C z (le_trans hd h) a) hj).andE₁
  have x := (image _ _ _ _ _ _ b hi).andE₁
  have y := (image _ _ _ _ _ _ b u).andE₁
  have p := (cell_congr (.eqRefl R) (scatter_move r D K z i hd h) (.eqRefl _)).eqTrans
    (invariant_at _ _ _ _ _ _ w x hj)
  exact (select_at _ _ _ _ _ _ _ _ u v y).eqTrans
    ((recode_congr p).eqTrans (select_at _ _ _ _ _ _ _ _ hi hj x).eqSymm)

#print axioms slice_shape
#print axioms slice_rows
#print axioms slice_equivariant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
