import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRange
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingPositive

/-! The discarded energy is no larger than the error of any approximation in the column span. Only the error of a chosen linear combination has to be priced. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPositiveRealArithmetic (positive_congr positive_add)
open SpreadGramError (residual subst_residual residual_at removed subst_removed apply_residual
  removed_energy sub_congr)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (same row read subst_same)
open SpreadMatrixCompression (energy energy_eq)
open SpreadPairingPositive (energy_positive)
open SpreadSplit.RegularFrame (contains combinations)
open SpreadLevelScale (share)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_column (x a y : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub x a) (qsub y a) ≐ qsub x y := by ipra_gauss_eq

theorem remove_approximation (P Y A M d : PTm n)
    (v : Γ ⊢[PRAAx] contains P A M d) :
    Γ ⊢[PRAAx] same (removed P (residual Y A M d) M d) (removed P Y M d) M d := by
  have t := apply_residual P Y A A M M d v
  unfold same row
  ipra_enter [hi,hj] with [t] using [subst_same,subst_removed,subst_residual,subst_cell]
  refine (residual_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (residual_at _ _ _ _ _ _ hi hj).eqSymm)
  exact (sub_congr (residual_at _ _ _ _ _ _ hi hj)
    ((read t hi hj).eqTrans (residual_at _ _ _ _ _ _ hi hj))).eqTrans (cancel_column _ _ _)

private theorem restore (x y z : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub x y) z ≐ qsub x (qsub y z) := by ipra_gauss_eq

theorem removed_share (P Z M d : PTm n)
    (o : Γ ⊢[PRAAx] orthogonal P M) (h : Γ ⊢[PRAAx] share Z M d) :
    Γ ⊢[PRAAx] share (removed P Z M d) M d := by
  have u := positive_add _ _ h (energy_positive (rightMap P Z M M d) M d)
  exact positive_congr ((restore _ _ _).eqTrans
    (sub_congr (.eqRefl _) (removed_energy _ _ _ _ o).eqSymm)) u

theorem share_of_fit (P A Y X M N d : PTm n)
    (o : Γ ⊢[PRAAx] orthogonal P M) (v : Γ ⊢[PRAAx] contains P A M N)
    (h : Γ ⊢[PRAAx] share (residual Y (rightMap A X M N d) M d) M d) :
    Γ ⊢[PRAAx] share (removed P Y M d) M d := by
  have u := remove_approximation P Y _ M d (combinations P A X M N d v)
  exact positive_congr (sub_congr (.eqRefl _) (energy_eq u)) (removed_share P _ M d o h)

#print axioms remove_approximation
#print axioms removed_share
#print axioms share_of_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
