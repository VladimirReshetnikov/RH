import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoIntegral

/-! # Quadratic multiplication and its norm on the power basis

In the basis 1, ω with ω² = a + bω, the columns of multiplication by v
represent v and vω. Thus v and its conjugate give integral matrix factors
of the scalar norm in either order. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra
open RationalIntegerNormalization (normalize subst_normalize normalize_unit_denominator)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalSignedInteger (normalize_one_congr normalize_one_mul normalize_one_add)
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normAction (a b : ZT n) (v : QT n) : PTm n :=
  square (normalize v.re one) (normalize (a*v.im) one)
    (normalize v.im one) (normalize (v.re+b*v.im) one)

theorem subst_normAction {m : ℕ} (σ : Fin n → PTm m) (a b : ZT n) (v : QT n) :
    Syn.subst σ (normAction a b v) =
      normAction (a.subst σ) (b.subst σ) ⟨v.re.subst σ,v.im.subst σ⟩ := by
  simp only [normAction,subst_square,subst_normalize,one,PTm.subst_zero,PTm.subst_succ,
    ZT.subst_mul,ZT.subst_add]

theorem integer_normAction (a b : ZT n) (v : QT n) :
    Γ ⊢[PRAAx] integerRect (normAction a b v) two two :=
  integer_square (normalize_unit_denominator _) (normalize_unit_denominator _)
    (normalize_unit_denominator _) (normalize_unit_denominator _)

private theorem normalized_dot {a b c d t : ZT n}
    (h : Γ ⊢[PRAAx] ZT.eq (a*c+b*d) t) :
    Γ ⊢[PRAAx] dot (normalize a one) (normalize b one)
      (normalize c one) (normalize d one) ≐ normalize t one :=
  (RationalAlgebra.add_congr (normalize_one_mul a c) (normalize_one_mul b d)).eqTrans
    ((normalize_one_add _ _).eqTrans (normalize_one_congr h))

theorem normAction_factor {a b : ZT n} {v w : QT n} {M : PTm n}
    (h : Γ ⊢[PRAAx] QT.eqFm (QT.mul a b v w) (QT.ofInt (ZT.ofNat M))) :
    Γ ⊢[PRAAx] RationalNormRows.factor (normAction a b v) (normAction a b w) two M := by
  unfold RationalNormRows.factor
  refine matEq_trans ?_ (scaled_border M)
  unfold normAction scaled
  apply RationalTwoByTwo.product <;> apply normalized_dot
  · exact h.andE₁
  · ipra_lc [QT.mul,QT.ofInt] ZT.toZ Γ a * ZT.toZ_eq h.andE₂
  · ipra_lc [QT.mul,QT.ofInt] ZT.toZ_eq h.andE₂
  · ipra_lc [QT.mul,QT.ofInt] ZT.toZ_eq h.andE₁ + ZT.toZ Γ b * ZT.toZ_eq h.andE₂

theorem norm_pair {a b : ZT n} {v : QT n} {M : PTm n}
    (e : Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm a b v) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] RationalNormRows.pair (normAction a b v)
      (normAction a b (QT.conj b v)) two M := by
  have g := HermitianForms.mul_conj (Γ := Γ) a b v
  have h : Γ ⊢[PRAAx] QT.eqFm (QT.mul a b v (QT.conj b v)) (QT.ofInt (ZT.ofNat M)) :=
    .andI (ZT.derive ((ZT.toZ_eq g.andE₁).trans (ZT.toZ_eq e))) g.andE₂
  refine .andI (integer_normAction _ _ _) (.andI (integer_normAction _ _ _)
    (.andI (normAction_factor h) (normAction_factor (QT.derive a b ?_))))
  rw [QT.toQ_mul,_root_.mul_comm,← QT.toQ_mul]
  exact QT.toQ_eq a b h

#print axioms subst_normAction
#print axioms integer_normAction
#print axioms normAction_factor
#print axioms norm_pair

end LeanProofs.IPRA.Analysis.RationalQuadratic
