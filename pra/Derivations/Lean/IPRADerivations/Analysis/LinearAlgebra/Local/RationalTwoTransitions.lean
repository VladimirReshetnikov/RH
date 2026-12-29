import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedShear

/-! # Using both arithmetic arrows at one finite precision

When evaluation supplies the projector comparisons for both
arrows, neither must be obtained by local inversion. In this
case e ≥ 2a suffices for the two corner bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p e a k A P m b c r t B C D U X Y Z V G F z S T : PTm n}

theorem two_transitions_respect (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p e k P m c t X Y Z V)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (fi : Γ ⊢[PRAAx] integralRect p F m m)
    (iS : Γ ⊢[PRAAx] integralRect p S m m) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (sg : Γ ⊢[PRAAx] matEq S (clearPower p a
      (matMul (complement (fractionalMove p a B U z m b r) m) G m m m) m) m m)
    (tf : Γ ⊢[PRAAx] matEq T (clearPower p a
      (matMul F (shear (fractionalMove p a B U z m b r) m) m m m) m) m m)
    (forward : Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A S m m m) (matMul S P m m m) m m)
    (back : Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul P T m m m) (matMul T A m m m) m m) :
    Γ ⊢[PRAAx] respects p (a+k) m r c U X G ⋏ respects p (a+k) m t b V B F := by
  have lo : Γ ⊢[PRAAx] le (e+(a+(a+k))) (e+(e+k)) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left e (add_le_add_right k he))
  have f := transition_corner hp iS x y lo (lowerAt lo forward)
  have g := transition_corner hp it y x lo (lowerAt lo back)
  unfold plane at x
  ipra_obtain ⟨_,_,_,_,_,_,_,ub,_⟩ := x
  exact transition_respects hp ig fi ub sg tf (.andI f g)

#print axioms two_transitions_respect

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
