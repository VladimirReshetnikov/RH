import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalOps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums

/-! # A left inverse for a horizontal concatenation

From L M = I, R V = I and R M = 0, the two row blocks of a left
inverse of [M V] are L (I − V R) and R. The verification applies
these rows to an arbitrary split input and specializes it to I. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t l d k M V L R X Y : PTm n}

def extendInverse (p t l d L V R : PTm n) :=
  vertical p l d t (mul p l t t L (residual p t d V R)) R

ipra_subst extendInverse [subst_vertical,subst_mul,subst_residual]

theorem extendInverse_lt (t L V R : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) :
    Γ ⊢[PRAAx] lt (extendInverse p t l d L V R) (size p N t) := vertical_lt _ _ _ hp hn

theorem residual_fixes (V : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (e : Γ ⊢[PRAAx] mul p d t l R M ≐ zero) :
    Γ ⊢[PRAAx] mul p t t l (residual p t d V R) M ≐ M := by
  have h := le_trans Common.one_le_two hp
  have a := (mul_eq p t d l (.eqRefl V) e).eqTrans (mul_zero _ _ _ _ h)
  exact (add_zero h (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans ((add_comm _ _ _ _ h).eqTrans
    ((add_eq _ _ _ a.eqSymm (.eqRefl _)).eqTrans (residual_decompose _ _ _ hp hm)))

theorem block_projection (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) (hz : Γ ⊢[PRAAx] mul p l t d L V ≐ zero)
    (hx : Γ ⊢[PRAAx] lt X (size p l k)) (Y : PTm n) :
    Γ ⊢[PRAAx] mul p l t k L (add p t k (mul p t l k M X) (mul p t d k V Y)) ≐ X := by
  have h := le_trans Common.one_le_two hp
  refine (mul_add _ _ _ _ _ _ h).eqTrans (Prf.eqTrans (add_eq _ _ _ ?_ ?_) (add_zero h hx))
  · exact (mul_assoc _ _ _ _ _ _ _ h).eqSymm.eqTrans
      ((mul_eq _ _ _ _ hl (.eqRefl _)).eqTrans (unit_mul hp hx))
  exact (mul_assoc _ _ _ _ _ _ _ h).eqSymm.eqTrans
    ((mul_eq _ _ _ _ hz (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ h))

theorem extendInverse_restores (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) (hr : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d)
    (hz : Γ ⊢[PRAAx] mul p d t l R M ≐ zero)
    (hx : Γ ⊢[PRAAx] lt X (size p l k)) (hy : Γ ⊢[PRAAx] lt Y (size p d k)) :
    Γ ⊢[PRAAx] mul p N t k (extendInverse p t l d L V R)
      (mul p t N k (horizontal p t l M V) (vertical p l d k X Y)) ≐ vertical p l d k X Y := by
  have h := le_trans Common.one_le_two hp
  have a := (mul_assoc l t t l L _ _ h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (residual_fixes V hp hm hz)).eqTrans hl)
  have b := (mul_assoc l t t d L _ _ h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (residual_kills hp hv hr)).eqTrans (mul_zero _ _ _ _ h))
  refine (mul_eq _ _ _ _ (.eqRefl _) (mul_horizontal_vertical _ _ _ _ h hn hm)).eqTrans ?_
  exact (vertical_mul_right _ _ _ _ _ h hn).eqTrans (vertical_eq _ _ _ _
    (block_projection hp a b hx _)
    ((mul_eq _ _ _ _ (.eqRefl _) (add_comm _ _ _ _ h)).eqTrans (block_projection hp hr hz hy _)))

theorem extendInverse_mul (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) (hr : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d)
    (hz : Γ ⊢[PRAAx] mul p d t l R M ≐ zero) :
    Γ ⊢[PRAAx] mul p N t N (extendInverse p t l d L V R) (horizontal p t l M V) ≐ unit p N := by
  have h := le_trans Common.one_le_two hp
  have e := extendInverse_restores hp hn hm hv hl hr hz (upperPart_lt l d N (unit p N) h)
    (lowerPart_lt l d N (unit p N) h)
  ipra_rw [vertical_parts h hn (unit_lt _ h)] at e using [subst_mul]
  exact (mul_unit hp (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans ((mul_assoc _ _ _ _ _ _ _ h).eqTrans e)

#print axioms extendInverse_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
