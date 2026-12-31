import IPRADerivations.Algebra.QuadraticSignedColumns
import IPRADerivations.Foundations.SignedBlockDiagonal
import IPRADerivations.Foundations.SignedDotUnitWeights

/-! # Products of row and column signatures

The weight at slot i V + j is the product of the corresponding signs.
Every slot therefore contributes with weight one modulo two. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowArgs (f : PTm 2) : PTm 2 := ZB.args ((signature f).val (var 0) (var 1)) (var 1)

def slotSigns (f g : PTm 2) : ZB := ZB.rowMajor (signature g).weighted (rowArgs f)

theorem slot_signs_at (f g : PTm 2) (V x i j : PTm n) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] ZT.eq ((slotSigns f g).val (i*V+j) (pairT V x))
      ((signature f).val i x * (signature g).val j x) := by
  refine ZT.eq_trans (ZB.rowMajor_at (signature g).weighted (rowArgs f) V x i j hj) ?_
  rw [rowArgs,inst2,ZB.subst_args,ZB.subst_val]
  exact ZB.weighted_at (signature g) ((signature f).val i x) j x

theorem signature_cases (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((signature f).val i x) (ZT.ofNat one) ⋎
      ZT.eq ((signature f).val i x) (-ZT.ofNat one) := by
  ipra_rcases eq_or_ne (inst2 f i x) zero as h | h
  · exact .orI₂ (signature_negative f i x h)
  · exact .orI₁ (signature_positive f i x h)

theorem slot_unit_weights (f g : PTm 2) (U V x : PTm n) :
    Γ ⊢[PRAAx] ZB.unitWeights (slotSigns f g) (U*V) (pairT V x) two := by
  unfold ZB.unitWeights
  ipra_enter [ht] using [subst_pairT,two]
  ipra_scope t sh Δ shifting [U,V,x]
  have r := ZB.rowMajor_index U' V' t ht
  have e := ZT.eq_trans (ZT.derive (ZB.toZ_val_congr (slotSigns f g) r.andE₂.andE₂
    (.eqRefl (pairT V' x')))) (slot_signs_at f g V' x' _ _ r.andE₂.andE₁)
  apply ZB.remainder_of_sign
  ipra_rcases signature_cases f (quo t V') x' as a | a with [e] <;>
    ipra_rcases signature_cases g (rem t V') x' as b | b with [a,e]
  case' h₁.h₁ => refine .orI₁ ?_
  case' h₁.h₂ => refine .orI₂ ?_
  case' h₂.h₁ => refine .orI₂ ?_
  case' h₂.h₂ => refine .orI₁ ?_
  all_goals
    refine ZT.eq_trans e (ZT.derive ?_)
    rw [ZT.toZ_mul,ZT.toZ_eq a,ZT.toZ_eq b]
    simp [ZT.toZ_ofNat]

#print axioms slot_signs_at
#print axioms signature_cases
#print axioms slot_unit_weights

end LeanProofs.IPRA.QBody
