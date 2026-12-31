import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConjugatePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticNormPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticStar

/-! # Conjugate multiplication operators on a quadratic order

For ω² = ω − c, an operator commuting with the companion matrix is
multiplication by its value at 1. Conjugation sends this operator to
multiplication by the conjugate of that value. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra
open RationalArithmetic (negative negative_guard)
open RationalCyclicAction (commutes)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra
open RationalRepresentations (represents_negative)
open RationalSignedInteger (code_of_value natCode natCode_represents normalize_one)
open RationalStarAlgebraTraceForm (inRegAlg stdCol matMul_stdCol)
open RationalTwoByTwo
open private normalized_dot from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticNormPair

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_nat (x : PTm n) :
    Γ ⊢[PRAAx] negative (natCode x) ≐ normalize (-ZT.ofNat x) one :=
  (code_of_value (negative_guard _) (represents_negative _ _ _ (natCode_represents x))).eqTrans
    (normalize_one _).eqSymm

private theorem dot_eq {a b c d e f g h : ZT n}
    (p : Γ ⊢[PRAAx] ZT.eq (a*c+b*d) (e*g+f*h)) :
    Γ ⊢[PRAAx] dot (normalize a one) (normalize b one) (normalize c one) (normalize d one) ≐
      dot (normalize e one) (normalize f one) (normalize g one) (normalize h one) :=
  (normalized_dot p).eqTrans (normalized_dot (ZT.derive rfl)).eqSymm

theorem normAction_regular (c : PTm n) (v : QT n) :
    Γ ⊢[PRAAx] inRegAlg (basis c) (stdCol two zero) two
      (normAction (-ZT.ofNat c) (ZT.ofNat one) v) := by
  refine matEq_symm (regular (companion_column c) ?_ (matEq_symm (matMul_stdCol _ _ _ _ low)))
  unfold commutes companion
  ipra_rw [negative_nat c] using [subst_matEq,subst_matMul,subst_square]
  unfold normAction
  refine matEq_trans ?_ (matEq_symm (RationalTwoByTwo.product
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)))
  apply RationalTwoByTwo.product <;> apply dot_eq <;> ipra_lc

theorem norm_conjugates (c : PTm n) (v : QT n) :
    let a := -ZT.ofNat c
    let b := ZT.ofNat one
    Γ ⊢[PRAAx] RationalNormRows.conjugatePair (basis c) (stdCol two zero) conjugation two
      (normAction a b v) (normAction a b (QT.conj b v)) := by
  dsimp only
  refine .andI (normAction_regular c v) (.andI (normAction_regular c _) ?_)
  have h : Γ ⊢[PRAAx] negative scalarOne ≐ normalize (-ZT.ofNat one) one := negative_nat one
  unfold conjugation
  ipra_rw [h] using [subst_matEq,subst_matMul,subst_square]
  unfold normAction
  refine matEq_trans ?_ (matEq_symm (RationalTwoByTwo.product
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)))
  apply RationalTwoByTwo.product <;> apply dot_eq <;> ipra_lc [QT.conj]

#print axioms normAction_regular
#print axioms norm_conjugates

end LeanProofs.IPRA.Analysis.RationalQuadratic
