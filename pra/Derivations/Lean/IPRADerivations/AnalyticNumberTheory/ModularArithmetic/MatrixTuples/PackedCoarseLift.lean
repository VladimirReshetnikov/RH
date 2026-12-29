import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisLift

/-! # Representatives of the coarse fibres

The identity has identity tag. Lifting entries without changing
their values gives a representative of any coarse code and
preserves invertibility. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d x l : PTm n}

theorem coarseTag.identity (a d h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inst2 (coarseTag deepLifts) (unit (pw p (signatureDepth a d h)) d)
      (coarseData p a d h) ≐ unit p d := by
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a d h))
  exact (coarseTag.reduce (a := a) (m := d) (h := h) hp (unit_lt d (le_trans Common.one_le_two hq))).eqTrans
    (changeBase_unit d hp.andE₁ hq)

theorem coarseTag.section_eq (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt x (size p d d)) :
    Γ ⊢[PRAAx] inst2 (coarseTag deepLifts) (changeBase p (pw p (signatureDepth a d h)) d d x)
      (coarseData p a d h) ≐ x := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have bound := le_base_pw (a := p) (signatureDepth_pos (Γ := Γ) a d h)
  have hi := changeBase_lt p d d x (le_trans pos bound)
  exact (coarseTag.reduce (a := a) (m := d) (h := h) hp hi).eqTrans (changeBase_section pos bound hx)

theorem coarseTag.lift (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (bx : Γ ⊢[PRAAx] basisChange p d x l) :
    let Q := pw p (signatureDepth a d h)
    let X := changeBase p Q d d x
    Γ ⊢[PRAAx] basisChange Q d X (frameInverse Q d d X) ⋏
      inst2 (coarseTag deepLifts) X (coarseData p a d h) ≐ x :=
  .andI (basisChange_section hp.andE₁ (signatureDepth_pos a d h) bx)
    (coarseTag.section_eq a h hp bx.andE₁)

#print axioms coarseTag.identity
#print axioms coarseTag.section_eq
#print axioms coarseTag.lift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
