import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeEquivariant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdentity

/-! The computed inverse acts by the adjoint. First recover
the identity from cancellation at the zero index. The argument
needs only the given multiplication and isometry tests. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_action (D : PTm 2) (p N s M y : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y) :
    Γ ⊢[PRAAx] identityCells (inst2 D zero y) M := by
  have hz := nonempty p N s f
  have e := (multiply_agrees p N s zero zero f hz hz).eqTrans (RegularFrame.translate_zero _ _ _ _ f hz)
  have a := cancel_motion D p N s M y zero zero f h hz hz
  ipra_rw [e] at a using [subst_same,subst_rightMap]
  exact identity_of_same (flip a) (unitary_at h hz).andE₁

theorem inverse_action (D : PTm 2) (p N s M y g : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let j := inst2 inverseIndex g (parameters p N s)
    Γ ⊢[PRAAx] same (adjoint (inst2 D j y) M M) (inst2 D g y) M M := by
  intro j
  have r := inverse_bounds p N s g f hg
  have e := (multiply_agrees p N s j g f r.andE₁ hg).eqTrans r.andE₂
  have a := cancel_motion D p N s M y j g f h r.andE₁ hg
  ipra_rw [e] at a using [subst_same,subst_rightMap]
  exact chain (flip (SpreadNeighborIdentity.right (unit_action D p N s M y f h)
    (SpreadNeighborIdentity.normal_star _ _))) a

#print axioms unit_action
#print axioms inverse_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
