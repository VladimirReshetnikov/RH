import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedPrecision

/-! # Recovering a change of basis from finite precision arrows

Cancelling the cleared product costs 2a digits. Conjugating the
forward product back through the shear costs another 2a. The
return product needs only the first cancellation. The action
comparison requires clearing one factor and undoing one shear. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m b r B U z M G F K L : PTm n}

theorem cleared_shear_factors (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p z b r) :
    let M := fractionalMove p a B U z m b r
    Γ ⊢[PRAAx] integralRect p (clearPower p a (complement M m) m) m m ⋏
      integralRect p (clearPower p a (shear M m) m) m m := by
  intro M
  have i := integralRect_identityMat p m hp
  have h := cleared_shear_integral a hp ib iu iz i i
  refine .andI (integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _)
    (of_equal hp ?_ (of_integral hp h.andE₁)))
    (integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _) (of_equal hp ?_ (of_integral hp h.andE₂)))
  · exact scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (matMul_id_right _ _ _))
  · exact scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (matMul_id_left _ _ _))

theorem shear_inverse_at (hp : Γ ⊢[PRAAx] prime p)
    (minus : Γ ⊢[PRAAx] integralRect p (clearPower p a (complement M m) m) m m)
    (plus : Γ ⊢[PRAAx] integralRect p (clearPower p a (shear M m) m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul (shear M m) (complement M m) m m m) (identityMat m) m m) :
    let S := clearPower p a (matMul (complement M m) G m m m) m
    let T := clearPower p a (matMul F (shear M m) m m m) m
    let H := scalarMat (natCode (pw p a * pw p a)) m
    (Γ ⊢[PRAAx] modAt p (a+(a+(a+(a+k)))) (matMul S T m m m) H m m) →
    (Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul T S m m m) H m m) →
    (Γ ⊢[PRAAx] modAt p k (matMul G F m m m) (identityMat m) m m ⋏
      modAt p k (matMul F G m m m) (identityMat m) m m) := by
  intro S T H st ts
  unfold S T H at st ts
  unfold clearPower at plus minus
  have h := rightAt_cleared hp (leftAt_cleared hp plus (cancel_cleared_product hp st)) minus
  refine .andI (congrAt hp h ?_ ?_) (congrAt hp (cancel_cleared_product hp ts) ?_ (matEq_refl _ _ _))
  all_goals ipra_mat_mul [inv]

theorem shear_action_at (hp : Γ ⊢[PRAAx] prime p)
    (plus : Γ ⊢[PRAAx] integralRect p (clearPower p a (shear M m) m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul (shear M m) (complement M m) m m m) (identityMat m) m m)
    (act : let S := clearPower p a (matMul (complement M m) G m m m) m
      Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul K S m m m) (matMul S L m m m) m m) :
    Γ ⊢[PRAAx] modAt p k (matMul (movedAction K M m) G m m m) (matMul G L m m m) m m := by
  unfold clearPower at plus
  refine congrAt hp (leftAt_cleared hp plus (cancel_cleared_action hp act)) ?_ ?_
  · unfold movedAction
    ipra_mat_mul
  · ipra_mat_mul [inv]

theorem shear_precision (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p z b r)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := fractionalMove p a B U z m b r
    let S := clearPower p a (matMul (complement M m) G m m m) m
    let T := clearPower p a (matMul F (shear M m) m m m) m
    let H := scalarMat (natCode (pw p a * pw p a)) m
    let N := a+(a+(a+(a+k)))
    (Γ ⊢[PRAAx] modAt p N (matMul S T m m m) H m m) →
    (Γ ⊢[PRAAx] modAt p N (matMul T S m m m) H m m) →
    (Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul K S m m m) (matMul S L m m m) m m) →
    (Γ ⊢[PRAAx] modAt p k (matMul G F m m m) (identityMat m) m m ⋏
      modAt p k (matMul F G m m m) (identityMat m) m m ⋏
      modAt p k (matMul (movedAction K M m) G m m m) (matMul G L m m m) m m) := by
  intro M S T H N st ts act
  have h := cleared_shear_factors a hp ib iu iz
  have inv := (fractionalMove_inverse p a z ub).andE₂
  have lo : Γ ⊢[PRAAx] le (a+(a+k)) N := le_trans (le_add_left _ a) (le_add_left _ a)
  have pair := shear_inverse_at hp h.andE₁ h.andE₂ inv st (lowerAt lo ts)
  exact ipra_and [pair.andE₁,pair.andE₂,shear_action_at hp h.andE₂ inv act]

#print axioms cleared_shear_factors
#print axioms shear_inverse_at
#print axioms shear_action_at
#print axioms shear_precision

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
