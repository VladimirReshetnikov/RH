import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedThroughMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearReversal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarLine

/-! # Transport of shear moves to a new pair of frames

Transport the solution at modulus P and the label at modulus q.
Reduction identifies the two lifts after multiplication by h.
A retraction in the reverse direction recovers each word even when
both transports include a sign change. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h b t c u L Q L' Q' W T W' T' R Z : PTm n}

theorem shearLabel_transport (u Q : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd q P)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L)
    (hr : Γ ⊢[PRAAx] lt R (size q b t)) :
    let S := through q c b t u (changeBase P q c b L) R (changeBase P q t u Q)
    Γ ⊢[PRAAx] changeBase P q c u (shearLabel q P c u W' S) ≐
      changeBase P q c u (through P c b t u L (shearLabel q P b t W R) Q) := by
  let A := changeBase P q c b L
  let B := changeBase P q t u Q
  have v := le_trans Common.one_le_two hq
  have red := changeBase_intertwine v hp hd (.eqRefl A) lw
  exact ipra_chain [shearLabel_reduce W' hq hp hd (through_lt c b t u A R B v),
    through_action_left t u R B v red,
    ← through_congr q c b t u (.eqRefl A) (shearLabel_reduce W hq hp hd hr) (.eqRefl B),
    ← changeBase_through c b t u L (shearLabel q P b t W R) Q v hp hd]

theorem shearTarget_transport (u Q : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (hq : Γ ⊢[PRAAx] le two q) (e : Γ ⊢[PRAAx] P ≐ h*q)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L)
    (hr : Γ ⊢[PRAAx] lt R (size q b t)) :
    let S := through q c b t u (changeBase P q c b L) R (changeBase P q t u Q)
    Γ ⊢[PRAAx] shearTarget q P c u W' h S ≐ through P c b t u L (shearTarget q P b t W h R) Q := by
  intro S
  let Y := shearLabel q P b t W R
  have f := le_trans Common.one_le_two hp
  have hd := dvd_of_multiple (e.eqTrans (IPRA.mul_comm _ _))
  have a := scalar_eq_of_reduce hp (le_trans Common.one_le_two hq) e
    (shearLabel_lt q c u W' S f) (through_lt c b t u L Y Q f) (shearLabel_transport u Q f hq hd lw hr)
  have s := scalarMatrix_slide_any (m := t) (t := u) (V := Q) h hp
  exact a.eqTrans (through_action_right c b L Y f s).eqSymm

theorem shearMove_transport (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L)
    (tq : Γ ⊢[PRAAx] mul P t t u T Q ≐ mul P t u u Q T')
    (move : Γ ⊢[PRAAx] shearMove q P b t W T h R Z) :
    let S := through q c b t u (changeBase P q c b L) R (changeBase P q t u Q)
    Γ ⊢[PRAAx] shearMove q P c u W' T' h S (through P c b t u L Z Q) := by
  have f := le_trans Common.one_le_two hp
  refine .andI (through_lt _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))
    (.andI (through_lt _ _ _ _ _ _ _ f) ?_)
  exact ipra_chain [add_eq P c u (through_action_left t u Z Q f lw)
    (shearTarget_transport u Q hp hq e lw move.andE₁),
    ← through_add c b t u L _ _ Q f,
    through_congr P c b t u (.eqRefl L) move.andE₂.andE₂ (.eqRefl Q),
    through_action_right c b L Z f tq]

theorem through_opposite (c b t u L Z Q : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] through P c b t u L (sub P b t zero Z) Q ≐
      sub P c u zero (through P c b t u L Z Q) := by
  refine add_cancel (C := through P c b t u L Z Q) hp (through_lt _ _ _ _ _ _ _ hp) (sub_lt _ _ _ _ hp) ?_
  exact ipra_chain [← through_add c b t u L _ _ Q hp,
    through_congr P c b t u (.eqRefl L) (opposite_add b t Z hp) (.eqRefl Q),
    mul_eq P c b u (.eqRefl L) (zero_mul_matrix b t u Q hp),mul_zero c b u L hp,
    ← opposite_add c u (through P c b t u L Z Q) hp]

theorem through_reverse (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (qq : Γ ⊢[PRAAx] mul P t u t Q Q' ≐ unit P t)
    (hz : Γ ⊢[PRAAx] lt Z (size P b t)) :
    let X := through P c b t u L Z Q
    Γ ⊢[PRAAx] sub P b t zero (through P b c u t L' (sub P c u zero X) Q') ≐ Z := by
  intro X
  have v := le_trans Common.one_le_two hp
  ipra_rw [through_opposite b c u t L' X Q' v] using [subst_sub]
  unfold X
  ipra_rw [through_retract hp ll qq hz] using [subst_sub]
  exact opposite_involutive v hz

#print axioms shearLabel_transport
#print axioms shearTarget_transport
#print axioms shearMove_transport
#print axioms through_opposite
#print axioms through_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
