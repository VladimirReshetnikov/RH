import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicOrbitCoordinates

/-! # Shifting the diagonal of a multiplication matrix

Restarting the companion orbit normalizes the input rows again. At
each evaluated coefficient the two stages compose by adding their
indices. This reads the diagonal for multiplication by XG directly
from the original orbit of G. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMonicCompanion (rowShape values values_congr)
open GaussianPolynomialMultiplicationMatrix
  (stage stageF stage_stored stored_congr bound matrix slot slot_range)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarDeterminant (evaluatedTable)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates weighted_restart)
open GaussianMonicCompanionAction (multiplication_matrix_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stage_shift (F G m x s j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (values (stage F (stage F G m zero zero s) m zero zero j) m x) r ≐
      entry (values (stage F G m zero zero (s+j)) m x) r := by
  let R := stage F G m zero zero s
  have width : Γ ⊢[PRAAx] bound zero zero s ≐ zero := by unfold bound; ipra_ring
  have hR : Γ ⊢[PRAAx] rowShape R m zero :=
    (stored_congr (.eqRefl _) (.eqRefl _) width
      (stage_stored F G m zero zero s hG)).andE₂.andE₁
  exact (literal_stage_coordinates F R m zero zero x j r hm hF hR hr).eqTrans
    ((weighted_restart F G m zero zero x s j r hm hF hG hr).eqTrans
      (literal_stage_coordinates F G m zero zero x (s+j) r hm hF hG hr).eqSymm)

theorem shift_diagonal (F G m x j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (evaluatedTable (matrix F (stage F G m zero zero one) m zero zero) m x) j j ≐
      entry (values (stage F G m zero zero (succ j)) m x) (slot m j) := by
  have index : Γ ⊢[PRAAx] one+j ≐ succ j := by ipra_ring
  refine (multiplication_matrix_cell F _ m zero zero x j j hj hj).eqTrans ?_
  refine (stage_shift F G m x one j _ hm hF hG (slot_range m j hj)).eqTrans ?_
  exact entry_congr (values_congr (congrAp2 stageF index (.eqRefl _)) (.eqRefl _) (.eqRefl _))
    (.eqRefl _)

#print axioms stage_shift
#print axioms shift_diagonal

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
