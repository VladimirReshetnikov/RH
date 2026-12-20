import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryScalar

/-! A square of an integral coefficient is the natural square of its magnitude. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCell (isIntCell isIntCell_sq isIntCell_qadd isIntCell_natural isIntCell_qzero
  isIntCell_qnegative)
open GaussianRationalHorner (qmul qadd qzero)
open GaussianRationalMetric (qsub qnegative_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add)
open Slim (size size_natural size_mul size_congr size_zero size_nil size_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d : PTm n}

theorem square (h : Γ ⊢[PRAAx] isIntCell X) :
    Γ ⊢[PRAAx] qmul X X ≐ naturalPoint (size X * size X) :=
  isIntCell_sq h

theorem square_zero (h : Γ ⊢[PRAAx] isIntCell X) (d : Γ ⊢[PRAAx] qmul X X ≐ qzero) :
    Γ ⊢[PRAAx] X ≐ qzero := by
  have t := (size_mul h h).eqSymm.eqTrans ((size_congr d).eqTrans size_zero)
  exact size_nil h (Common.le_of_sq_le (le_congr (.eqRefl _) (t.eqTrans (by ipra_ring)) (le_refl _)))

theorem norm_read (x : Γ ⊢[PRAAx] isIntCell X) (y : Γ ⊢[PRAAx] isIntCell Y)
    (h : Γ ⊢[PRAAx] qadd (qmul X X) (qmul (naturalPoint (num 9239)) (qmul Y Y)) ≐
      qmul (naturalPoint d) (qsub qzero Y)) :
    Γ ⊢[PRAAx] size X * size X + num 9239 * (size Y * size Y) ≐ d * size Y := by
  have g := (qadd_congr (square x) ((qmul_congr (.eqRefl _) (square y)).eqTrans
    (natural_point_mul (num 9239) _))).eqTrans (natural_point_add _ _)
  have t : Γ ⊢[PRAAx] size (qsub qzero Y) ≐ size Y :=
    (size_congr (qzero_add _ (qnegative_canonical Y))).eqTrans (size_neg y)
  exact (size_natural _).eqSymm.eqTrans ((size_congr (g.eqSymm.eqTrans h)).eqTrans
    ((size_mul (isIntCell_natural _) (isIntCell_qadd isIntCell_qzero (isIntCell_qnegative y))).eqTrans
      (congrMul (size_natural _) t)))

#print axioms square
#print axioms square_zero
#print axioms norm_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
