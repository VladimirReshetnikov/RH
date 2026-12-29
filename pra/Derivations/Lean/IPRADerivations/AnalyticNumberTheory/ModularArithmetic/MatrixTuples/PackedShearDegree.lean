import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomTransport

/-! # Invariance of the number of indexed shear moves

A split injection in each direction forces equality of dimensions
at the comparison modulus P. Consequently the label counts agree
at every base q, even without a comparison between q and P. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P b c t u L Q L' Q' W T W' T' : PTm n}

def shearDegree (q P b t W T : PTm n) := size q b t * homCount P b t W T

ipra_subst shearDegree [subst_size,subst_homCount]

theorem size_of_inverse_pairs (q : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (ll' : Γ ⊢[PRAAx] mul P c b c L L' ≐ unit P c)
    (qq : Γ ⊢[PRAAx] mul P t u t Q Q' ≐ unit P t)
    (qq' : Γ ⊢[PRAAx] mul P u t u Q' Q ≐ unit P u) :
    Γ ⊢[PRAAx] size q b t ≐ size q c u := by
  have h := le_antisymm (width_le_height hp ll) (width_le_height hp ll')
  have k := le_antisymm (width_le_height hp qq) (width_le_height hp qq')
  exact congrAp2 powF k (congrAp2 powF h (.eqRefl q))

theorem shearDegree_eq (q : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (ll' : Γ ⊢[PRAAx] mul P c b c L L' ≐ unit P c)
    (qq : Γ ⊢[PRAAx] mul P t u t Q Q' ≐ unit P t)
    (qq' : Γ ⊢[PRAAx] mul P u t u Q' Q ≐ unit P u)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L)
    (tq : Γ ⊢[PRAAx] mul P t t u T Q ≐ mul P t u u Q T') :
    Γ ⊢[PRAAx] shearDegree q P b t W T ≐ shearDegree q P c u W' T' :=
  congrMul (size_of_inverse_pairs q hp ll ll' qq qq') (homCount_transport hp ll ll' qq qq' lw tq)

#print axioms size_of_inverse_pairs
#print axioms shearDegree_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
