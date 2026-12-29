import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomQuotient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLineFlag
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerObstruction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSelectors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceHead

/-! # The first coordinate and tail quotient of a triangular action

The upper-right block affects neither the action on the first coordinate
line nor the induced action on the remaining coordinates. Both coordinate
maps split, so they are nonzero whenever the tail has positive dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t D U : PTm n}

def firstAxis (p t : PTm n) := headIn p one t
def tailProjection (p t : PTm n) := tailOut p one t

ipra_subst firstAxis [subst_headIn]
ipra_subst tailProjection [subst_tailOut]

theorem triangular_lineFlag (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (hd : Γ ⊢[PRAAx] lt D (size p one one))
    (hu : Γ ⊢[PRAAx] lt U (size p t t)) (fu : Γ ⊢[PRAAx] frameTest p t t U ≐ one) :
    Γ ⊢[PRAAx] lineFlag p N t (firstAxis p t) (tailProjection p t)
      (triangular p N one t D X U) D U := by
  have h := le_trans Common.one_le_two hp
  have e := (mul_unit hp hu).eqTrans (unit_mul hp hu).eqSymm
  refine ipra_and [?_,(extend_quotient D X hp hn (unit_lt t h) e).eqSymm,hu,fu]
  exact ipra_chain [horizontal_first (vertical p one t t X U) hp hn (vertical_lt one D zero h hn),
    ← first_inclusion_mul hp hn hd]

theorem axis_and_tail (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one+t)
    (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] lt (firstAxis p t) (size p N one) ⋏ neg (firstAxis p t ≐ zero) ⋏
      lt (tailProjection p t) (size p t N) ⋏ neg (tailProjection p t ≐ zero) := by
  have h := le_trans Common.one_le_two hp
  have left := horizontal_first zero hp hn (unit_lt one h)
  exact ipra_and [headIn_lt h hn,(split_maps_ne_zero hp (le_refl one) left).andE₂,
    horizontal_lt hn (zero_lt t one h) (unit_lt t h),(split_maps_ne_zero hp ht (tailOut_tailIn hp hn)).andE₁]

#print axioms triangular_lineFlag
#print axioms axis_and_tail

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
