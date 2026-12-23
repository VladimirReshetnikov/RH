import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicReadback
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression

/-! # Companion orbit formula for a rational monic action

The coefficient rows of G run from highest to lowest degree. Column j of
its multiplication matrix combines the companion powers starting at j
with those coefficients. The result uses ascending powers. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open GaussianMonicCompanionAction (column column_lookup multiplication_matrix_cell)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates)
open GaussianMonicShiftedOrbit (orbitTable subst_orbitTable subst_column weighted_cell)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianScalarColumnSelection (cell_congr)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionOrbit (Z m j : PTm n) :=
  orbitTable (matrix Z m one) m zero (embed scalarZero) m j

def actionWeights (G m : PTm n) := column (scalarRows G m) m

ipra_subst actionOrbit [subst_orbitTable,subst_matrix,subst_embed,subst_scalarZero]
ipra_subst actionWeights [subst_column,subst_scalarRows]

theorem action_dot (Z G m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action Z G m) i j ≐
      scalarDot (actionOrbit Z m j) (actionWeights G m) m (slot m i) zero := by
  let F := matrix Z m one
  let H := matrix G m one
  let x := embed (scalarZero : PTm n)
  have hr := slot_range m i hi
  have hm := le_trans (Common.one_le_succ i) hi
  exact (multiplication_matrix_cell F H m zero zero x i j hi hj).eqTrans
    ((literal_stage_coordinates F H m zero zero x j (slot m i) hm
      (embedded_row_shape Z m zero) (embedded_row_shape G m zero) hr).eqTrans
      (weighted_cell F m zero x m j (scalarRows G m) (slot m i) hr))

theorem action_weights_at (G m b : PTm n) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (actionWeights G m) b zero ≐ embed (cell G b zero) :=
  (column_lookup (scalarRows G m) m b hb).eqTrans (RationalScalarRows.row_value G m b hb)

theorem action_first (Z G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (action Z G m) i zero ≐ embed (cell G (slot m i) zero) :=
  (cell_congr (.eqRefl _) (slot_complement m i hi).eqSymm (.eqRefl _)).eqTrans
    (RationalMonicReadback.first_cell Z G m (slot m i) (slot_range m i hi))

#print axioms action_dot
#print axioms action_weights_at
#print axioms action_first

end LeanProofs.IPRA.Analysis.RationalMonicAction
