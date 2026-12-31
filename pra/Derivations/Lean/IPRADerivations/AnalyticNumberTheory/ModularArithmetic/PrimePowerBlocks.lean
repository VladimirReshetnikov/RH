import IPRADerivations.Algebra.QuadraticMatrixBlocks
import IPRADerivations.Algebra.QuadraticMatrixSlots
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerFlat

/-! # Reading a local linear transformation from its output blocks

Pack the result of F v into L blocks of width R and flatten the
blocks in the order used by the inverse row. This recovers the
original matrix product at every tested prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.QBody
  (blocks blockArgs blocks_at product mulArgs shift_blockArgs congr_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatten (Y : QBody) : QBody := ⟨flat Y.re,flat Y.im⟩

theorem blocks_product (F V : QBody) (a b : ZT n) (R N j z w p i : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((flatten (blocks F V)).cell p i (pairT R (blockArgs a b R N j z w)))
      (product F V a b N i j (pairT p z) w) := by
  let x := blockArgs a b R N j z w
  let Y := blocks F V
  have h : Γ ⊢[PRAAx] QT.eqFm ((flatten Y).cell p i (pairT R x))
      (Y.cell (quo i R) (rem i R) (pairT p x)) :=
    .andI (flat_read Y.re R x p i) (flat_read Y.im R x p i)
  have t := blocks_at (Γ := Γ) F V a b R N j z w p (quo i R) (rem i R)
  have e := (div_mod_eq (Γ := Γ) i R).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have c := (F.mul V).cell_congr (mulArgs a b N (pairT p z) w) e (.eqRefl j)
  apply QT.derive a b
  refine (QT.toQ_eq a b h).trans ((QT.toQ_eq a b t).trans ?_)
  exact (QT.toQ_eq a b (F.mul_at V a b N _ j _ w)).symm.trans
    ((QT.toQ_eq a b c).symm.trans (QT.toQ_eq a b (F.mul_at V a b N i j _ w)))

theorem blocks_forward (F V : QBody) (a b : ZT n) (K L R N j z w : PTm n) :
    Γ ⊢[PRAAx] forwardParts (flatten (blocks F V)) F V a b K (L*R) N j
      (pairT R (blockArgs a b R N j z w)) z w := by
  refine .allImpI (.impI ?_)
  ipra_scope p sh Δ
  have pos := part_positive (Γ := Δ) p (sh K) Prf.hyp0
  rw [shift_pairT,shift_blockArgs]
  refine .allImpI (congr_of_eq (Order.shift_one_le pos).wk ?_)
  rw [shift_pairT,shift_pairT,shift_blockArgs]
  exact blocks_product F V _ _ _ _ _ _ _ _ _

#print axioms blocks_product
#print axioms blocks_forward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
