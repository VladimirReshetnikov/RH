import IPRADerivations.Algebra.FiniteSeries.CoordinateMapLeading
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # The first surviving row of a projected coordinate action

The projection is idempotent on the short row, so multiplication
by the chosen monic unit fixes that row. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def actionResidue (p I N f B : PTm n) :=
  lt (succ I) N ⟶ jetVanish p I N (projectJet p I N f) (succ I) ⋏
    scalarVector p I one (entry f (succ I)) ≐ scalarVector p I one B

variable [MonicCoefficients] [CoordinateCoefficients]

theorem projected_coordinate_leading_at (q p D I J R S U T d E f B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (lo : Γ ⊢[PRAAx] le one J) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hr : Γ ⊢[PRAAx] lt U (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p J U T (pairT p J))
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (row : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶
      jetVanish p J (succ d) (projectJet p J (succ d) f) (succ I) ⋏
        scalarVector p J one (entry f (succ I)) ≐ scalarVector p J one B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶
      scalarVector p J one (entry (coordinateAction q D R S d E f) (succ I)) ≐ scalarVector p J one B := by
  have pos := le_trans Common.one_le_two hp
  refine .impI ?_
  have hi : lt (succ I) (succ d) :: Γ ⊢[PRAAx] lt (succ I) (succ d) := .hyp0
  have data := row.wk.impE hi
  let b := entry (projectJet p J (succ d) f) (succ I)
  have fix : lt (succ I) (succ d) :: Γ ⊢[PRAAx] coeffMul p J U T (coeffUnit p J U T) b ≐ b := by
    refine (MonicCoefficients.monic_unit_action _ _ _ _ _ hp.wk lo.wk hr.wk).eqTrans ?_
    have atRow := project_jet_at p J (succ d) f (succ I) hi
    refine (scalar_right_congr _ _ _ atRow).eqTrans ?_
    rw [coordinate_scale]
    exact (shrink_scalar _ _ _ _ pos.wk (le_refl J)).eqTrans atRow.eqSymm
  have coo := coordinate_map_leading projectBody q D R S p J U T (pairT p J) d E f
    (succ I) hom.wk hq.wk hD.wk hR.wk hp.wk lo.wk hr.wk hd.wk (Common.one_le_succ I) hi he.wk data.andE₁ fix
  exact (project_body _ _ _).eqSymm.eqTrans (coo.eqTrans ((project_body _ _ _).eqTrans data.andE₂))

theorem projected_coordinate_leading (q p D I R S d E f B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (lo : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I zero zero (pairT p I))
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (row : Γ ⊢[PRAAx] actionResidue p I (succ d) f B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶
      scalarVector p I one (entry (coordinateAction q D R S d E f) (succ I)) ≐ scalarVector p I one B :=
  projected_coordinate_leading_at q p D I I R S zero zero d E f B hp hq lo hD hR
    (pw_one_le (le_trans Common.one_le_two hp) I) hom hd he row

#print axioms projected_coordinate_leading_at
#print axioms projected_coordinate_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
