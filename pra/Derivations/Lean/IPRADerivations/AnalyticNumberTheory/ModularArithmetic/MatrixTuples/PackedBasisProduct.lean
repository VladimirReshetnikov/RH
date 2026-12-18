import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearTransportProduct

/-! # Composition of packed changes of basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N K J P Q A : PTm n}

theorem basisChange_comp (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p N K J) (a : Γ ⊢[PRAAx] basisChange p N P Q) :
    Γ ⊢[PRAAx] basisChange p N (mul p N N N P K) (mul p N N N J Q) := by
  have u := le_trans Common.one_le_two hp
  refine .andI (mul_lt _ _ _ _ _ u) (.andI (mul_lt _ _ _ _ _ u) ?_)
  exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (frame_recovers hp a.andE₂.andE₂ b.andE₁)).eqTrans b.andE₂.andE₂)

theorem conjugate_comp (N K J P Q A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] conjugate p N (mul p N N N P K) (mul p N N N J Q) A ≐
      conjugate p N P Q (conjugate p N K J A) :=
  (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans
    (mul_eq _ _ _ _ ((mul_eq _ _ _ _ (mul_assoc _ _ _ _ _ _ _ hp) (.eqRefl _)).eqTrans
      (mul_assoc _ _ _ _ _ _ _ hp)) (.eqRefl _))

theorem fixesFirst_product (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] fixesFirst p N P) (b : Γ ⊢[PRAAx] fixesFirst p N K) :
    Γ ⊢[PRAAx] fixesFirst p N (mul p N N N P K) := by
  unfold fixesFirst
  ipra_enter [hi] with [hp,a,b] using [subst_fixesFirst,subst_entry,subst_mul]
  exact (first_product _ hp b hi).eqTrans (fixesFirst_at a hi)

theorem conjugate_frame (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] basisChange p N K J)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one) :
    Γ ⊢[PRAAx] frameTest p N N (conjugate p N K J A) ≐ one :=
  frameTest_mul hp b.andE₂.andE₁ (frameTest_mul hp ha (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂) g)
    (frameTest_of b.andE₁ (basisChange_reverse hp b))

#print axioms basisChange_comp
#print axioms conjugate_comp
#print axioms fixesFirst_product
#print axioms conjugate_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
