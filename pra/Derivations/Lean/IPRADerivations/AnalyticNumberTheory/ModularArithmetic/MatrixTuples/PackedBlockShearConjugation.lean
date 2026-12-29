import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSelectorFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearAddition

/-! # Block shears in complementary coordinates

For K = [B D] with inverse L formed by stacking C over U, the
conjugate of the standard shear with parameter R is I + (B R) U.
The same pair of coordinates works for every parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b r B C D U R : PTm n}

theorem basisChange_of_partition (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] m ≐ b+r)
    (hb : Γ ⊢[PRAAx] lt B (size p m b)) (hd : Γ ⊢[PRAAx] lt D (size p m r))
    (part : Γ ⊢[PRAAx] add p m m (mul p m b m B C) (mul p m r m D U) ≐ unit p m) :
    Γ ⊢[PRAAx] basisChange p m (horizontal p m b B D) (vertical p b r m C U) := by
  have u := le_trans Common.one_le_two hp
  have hl := vertical_lt m C U u hm
  have kl := (mul_horizontal_vertical m D C U u hm hb).eqTrans part
  exact .andI (horizontal_lt hm hb hd) (.andI hl (reverse_inverse hp hl kl))

theorem conjugate_blockShear (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] m ≐ b+r)
    (hb : Γ ⊢[PRAAx] lt B (size p m b)) (hu : Γ ⊢[PRAAx] lt U (size p r m))
    (basis : Γ ⊢[PRAAx] basisChange p m (horizontal p m b B D) (vertical p b r m C U))
    (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    Γ ⊢[PRAAx] conjugate p m (horizontal p m b B D) (vertical p b r m C U)
      (blockShear p m b r R) ≐ add p m m (unit p m) (mul p m r m (mul p m b r B R) U) := by
  have u := le_trans Common.one_le_two hp
  have tail := (tailOut_mul hp hm basis.andE₂.andE₁).eqTrans (lower_vertical b C u hu)
  refine (mul_eq _ _ _ _ (mul_blockShear hp hm basis.andE₁ hr) (.eqRefl _)).eqTrans ?_
  refine (add_mul _ _ _ _ _ _ u).eqTrans (add_eq _ _ _ (basisChange_reverse hp basis) ?_)
  exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans
    (mul_eq _ _ _ _ (mul_eq _ _ _ _ (horizontal_first D hp hm hb) (.eqRefl R)) tail)

#print axioms basisChange_of_partition
#print axioms conjugate_blockShear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
