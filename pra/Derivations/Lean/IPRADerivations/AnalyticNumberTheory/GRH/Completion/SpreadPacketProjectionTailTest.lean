import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSlotLoss

/-! Use the actual coordinates QY for reconstruction. Their squared error equals the energy in the omitted slots after reflection, so no free approximation table is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadGramError (residual subst_residual residual_at lost sub_congr)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same row read subst_same assoc)
open SpreadMatrixCompression (energy energy_eq)
open SpreadProjectionPairing (orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residual_equal (Y X Z M d : PTm n) (e : Γ ⊢[PRAAx] same X Z M d) :
    Γ ⊢[PRAAx] same (residual Y X M d) (residual Y Z M d) M d := by
  unfold same row
  ipra_enter [hi,hj] with [e] using [subst_same,subst_residual,subst_cell]
  exact (residual_at _ _ _ _ _ _ hi hj).eqTrans
    ((sub_congr (.eqRefl _) (read e hi hj)).eqTrans (residual_at _ _ _ _ _ _ hi hj).eqSymm)

theorem exact_reconstruction (Q Y v M d : PTm n) :
    let W := rightMap Q Y v M d
    Γ ⊢[PRAAx] same (lost Q Y v M d) (residual Y (rightMap (adjoint Q v M) W M v d) M d) M d :=
  residual_equal _ _ _ _ _ (assoc (adjoint Q v M) Q Y M v M d)

def tailTest (Z D K C d w : PTm n) :=
  positive (qsub (naturalPoint (d*w)) (tailEnergy Z D K C d))

theorem error_of_tail (P Y D K C d w : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K) (o : Γ ⊢[PRAAx] orthogonal P (K*C))
    (e : Γ ⊢[PRAAx] tailTest (rightMap (reflection P (K*C)) Y (K*C) (K*C) d) D K C d w) :
    let Q := slice (reflection P (K*C)) D K C
    Γ ⊢[PRAAx] errorBound Q Y (rightMap Q Y (D*C) (K*C) d) (D*C) (K*C) d w := by
  intro Q
  have b := (slot_loss P Y D K C d hd h o).eqSymm.eqTrans
    (energy_eq (exact_reconstruction Q Y _ _ _))
  exact positive_congr (sub_congr (.eqRefl _) b) e

#print axioms residual_equal
#print axioms exact_reconstruction
#print axioms error_of_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
