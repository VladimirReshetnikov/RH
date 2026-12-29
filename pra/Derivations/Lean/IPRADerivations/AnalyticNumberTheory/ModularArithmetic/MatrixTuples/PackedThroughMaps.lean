import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearAddition

/-! # Changing both coordinates of a packed rectangle

The map Z ↦ L Z Q respects addition, reduction and the two actions
of an intertwining square. A left inverse of L and a right inverse
of Q recover Z. The dimensions may differ on the two sides. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q b t c u L Q L' Q' W T W' T' Z X : PTm n}

theorem through_congr (P c b t u : PTm n) (l : Γ ⊢[PRAAx] L ≐ L')
    (z : Γ ⊢[PRAAx] Z ≐ X) (r : Γ ⊢[PRAAx] Q ≐ Q') :
    Γ ⊢[PRAAx] through P c b t u L Z Q ≐ through P c b t u L' X Q' :=
  mul_eq P c b u l (mul_eq P b t u z r)

theorem through_add (c b t u L Z X Q : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] through P c b t u L (add P b t Z X) Q ≐
      add P c u (through P c b t u L Z Q) (through P c b t u L X Q) :=
  (mul_eq P c b u (.eqRefl L) (add_mul b t u Z X Q hp)).eqTrans (mul_add c b u L _ _ hp)

theorem through_action_left (t u Z Q : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L) :
    Γ ⊢[PRAAx] mul P c c u W' (through P c b t u L Z Q) ≐
      through P c b t u L (mul P b b t W Z) Q :=
  ipra_chain [mul_through t u Z Q hp lw.eqSymm,
    mul_eq P c t u (mul_assoc c b b t L W Z hp) (.eqRefl Q),mul_assoc c b t u _ _ _ hp]

theorem through_action_right (c b L Z : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (tq : Γ ⊢[PRAAx] mul P t t u T Q ≐ mul P t u u Q T') :
    Γ ⊢[PRAAx] through P c b t u L (mul P b t t Z T) Q ≐
      mul P c u u (through P c b t u L Z Q) T' := by
  refine Prf.eqTrans (mul_eq P c b u (.eqRefl L) ?_) (mul_assoc c b u u L (mul P b t u Z Q) T' hp).eqSymm
  exact ipra_chain [mul_assoc b t t u Z T Q hp,mul_eq P b t u (.eqRefl Z) tq,
    ← mul_assoc b t u u Z Q T' hp]

theorem changeBase_through (c b t u L Z Q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd q P) :
    Γ ⊢[PRAAx] changeBase P q c u (through P c b t u L Z Q) ≐
      through q c b t u (changeBase P q c b L) (changeBase P q b t Z) (changeBase P q t u Q) :=
  (changeBase_mul c b u L (mul P b t u Z Q) hq hp hd).eqTrans
    (mul_eq q c b u (.eqRefl _) (changeBase_mul b t u Z Q hq hp hd))

theorem changeBase_retraction (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two P)
    (hd : Γ ⊢[PRAAx] dvd q P) (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b) :
    Γ ⊢[PRAAx] mul q b c b (changeBase P q b c L') (changeBase P q c b L) ≐ unit q b :=
  ipra_chain [← changeBase_mul b c b L' L (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp) hd,
    changeBase_eq P q b b ll,changeBase_unit b hq hp]

theorem through_retract (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (qq : Γ ⊢[PRAAx] mul P t u t Q Q' ≐ unit P t)
    (hz : Γ ⊢[PRAAx] lt Z (size P b t)) :
    Γ ⊢[PRAAx] through P b c u t L' (through P c b t u L Z Q) Q' ≐ Z := by
  have v := le_trans Common.one_le_two hp
  exact ipra_chain [← mul_assoc b c u t L' (through P c b t u L Z Q) Q' v,
    mul_eq P b u t (frame_recovers hp ll (mul_lt b t u Z Q v)) (.eqRefl Q'),
    mul_assoc b t u t Z Q Q' v,mul_eq P b t t (.eqRefl Z) qq,mul_unit hp hz]

#print axioms through_congr
#print axioms through_add
#print axioms through_action_left
#print axioms through_action_right
#print axioms changeBase_through
#print axioms changeBase_retraction
#print axioms through_retract

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
