import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwoTransitions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearPrecision

/-! # Local data obtained from two cleared arithmetic maps

Both products, both actions and both projector comparisons are
read at the same precision. Interchanging the maps and the two
ends preserves the data without any matrix inversion. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat subst_scalarMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p e a k A P m b c r t B C D U X Y Z V G F K L z S T : PTm n}

def arrowPair (p a e k m A P K L S T : PTm n) :=
  let h := scalarMat (natCode (pw p a * pw p a)) m
  let w := e+(e+k)
  integralRect p S m m ⋏ integralRect p T m m ⋏
    modAt p w (matMul S T m m m) h m m ⋏ modAt p w (matMul T S m m m) h m m ⋏
    modAt p w (matMul A S m m m) (matMul S P m m m) m m ⋏
    modAt p w (matMul P T m m m) (matMul T A m m m) m m ⋏
    modAt p w (matMul K S m m m) (matMul S L m m m) m m ⋏
    modAt p w (matMul L T m m m) (matMul T K m m m) m m

ipra_subst arrowPair [subst_scalarMat,subst_natCode,subst_ap2,subst_integralRect,subst_modAt,subst_matMul]

theorem arrowPair_swap (h : Γ ⊢[PRAAx] arrowPair p a e k m A P K L S T) :
    Γ ⊢[PRAAx] arrowPair p a e k m P A L K T S := by
  dsimp only [arrowPair] at h
  ipra_obtain ⟨s,t,st,ts,x,y,f,g⟩ := h
  exact ipra_and [t,s,ts,st,y,x,g,f]

theorem arrowPair_comparison (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p e k P m c t X Y Z V)
    (iz : Γ ⊢[PRAAx] integralRect p z b r)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (fi : Γ ⊢[PRAAx] integralRect p F m m)
    (sg : Γ ⊢[PRAAx] matEq S (clearPower p a
      (matMul (complement (fractionalMove p a B U z m b r) m) G m m m) m) m m)
    (tf : Γ ⊢[PRAAx] matEq T (clearPower p a
      (matMul F (shear (fractionalMove p a B U z m b r) m) m m m) m) m m)
    (pair : Γ ⊢[PRAAx] arrowPair p a e k m A P K L S T) :
    let M := fractionalMove p a B U z m b r
    Γ ⊢[PRAAx] respects p (a+k) m r c U X G ⋏ respects p (a+k) m t b V B F ⋏
      modAt p k (matMul G F m m m) (identityMat m) m m ⋏
      modAt p k (matMul F G m m m) (identityMat m) m m ⋏
      modAt p k (matMul (movedAction K M m) G m m m) (matMul G L m m m) m m := by
  dsimp only [arrowPair] at pair
  ipra_obtain ⟨iS,it,st,ts,forward,back,act,_⟩ := pair
  have ok := two_transitions_respect hp he x y ig fi iS it sg tf forward back
  unfold plane at x
  ipra_obtain ⟨ib,_,_,iu,_,_,_,ub,_⟩ := x
  have hi : Γ ⊢[PRAAx] le (a+(a+(a+(a+k)))) (e+(e+k)) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ he (add_le_add_right k he))
  have lo := le_trans (le_add_left _ a) (le_trans (le_add_left _ a) hi)
  refine ipra_and [ok.andE₁,ok.andE₂,shear_precision hp ib iu iz ub ?_ ?_ ?_]
  · exact congrAt hp (lowerAt hi st) (matEq_symm (matEq_matMul sg tf)) (matEq_refl _ _ _)
  · exact congrAt hp (lowerAt hi ts) (matEq_symm (matEq_matMul tf sg)) (matEq_refl _ _ _)
  · exact congrAt hp (lowerAt lo act) (matMul_congr_right K m m m (matEq_symm sg))
      (matMul_congr_left L m m m sg)

#print axioms arrowPair_swap
#print axioms arrowPair_comparison

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
