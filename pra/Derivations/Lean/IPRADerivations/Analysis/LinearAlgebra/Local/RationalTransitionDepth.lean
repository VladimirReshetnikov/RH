import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameMaps
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMovedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransitionPairing

/-! # Precision of both lower corners of a cleared transition

The reverse intertwining equation costs 2a digits. When e ≥ 4a,
both cleared corners still vanish at precision 2a+k. Removing the
common factor p^a leaves a+k digits, including 2a+1 when k=a+1.
The shear has no effect on these two corners because U B = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress embed shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p e a k A A' m b c r t B C D U X Y Z V S T F G z : PTm n}

theorem transition_depth (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+(a+(a+a))) e)
    (x : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p e k A' m c t X Y Z V)
    (iS : Γ ⊢[PRAAx] integralRect p S m m) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (st : Γ ⊢[PRAAx] matEq (matMul S T m m m) (scalarMat (natCode (pw p a * pw p a)) m) m m)
    (ts : Γ ⊢[PRAAx] matEq (matMul T S m m m) (scalarMat (natCode (pw p a * pw p a)) m) m m)
    (comm : Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A S m m m) (matMul S A' m m m) m m) :
    Γ ⊢[PRAAx] bound p (compress U X S m r c) r c (ZT.ofNat (a+(a+k))) ⋏
      bound p (compress V B T m t b) t b (ZT.ofNat (a+(a+k))) := by
  have hi : Γ ⊢[PRAAx] le (a+(a+(e+(a+(a+k))))) (e+(e+k)) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left e (add_le_add_right k he))
  have lo := le_trans (le_add_left _ a) (le_trans (le_add_left _ a) hi)
  exact .andI (transition_corner hp iS x y lo (lowerAt lo comm))
    (transition_corner hp it y x lo (reverse_transition hp it st ts (lowerAt hi comm)))

theorem transition_respects (hp : Γ ⊢[PRAAx] prime p)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (iF : Γ ⊢[PRAAx] integralRect p F m m)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (sg : Γ ⊢[PRAAx] matEq S (scaleMat (natCode (pw p a))
      (matMul (complement (fractionalMove p a B U z m b r) m) G m m m) m m) m m)
    (tf : Γ ⊢[PRAAx] matEq T (scaleMat (natCode (pw p a))
      (matMul F (shear (fractionalMove p a B U z m b r) m) m m m) m m) m m)
    (h : Γ ⊢[PRAAx] bound p (compress U X S m r c) r c (ZT.ofNat (a+k)) ⋏
      bound p (compress V B T m t b) t b (ZT.ofNat (a+k))) :
    Γ ⊢[PRAAx] respects p k m r c U X G ⋏ respects p k m t b V B F := by
  refine .andI (.andI ig (cancel_power_bound (e := a) hp (of_equal hp (matEq_symm ?_) h.andE₁)))
    (.andI iF (cancel_power_bound (e := a) hp (of_equal hp (matEq_symm ?_) h.andE₂)))
  · unfold compress
    refine matEq_trans (matMul_congr_left X r m c (matMul_congr_right U r m m sg)) ?_
    unfold fractionalMove complement embed
    ipra_mat_expr [ub]
  · unfold compress
    refine matEq_trans (matMul_congr_left B t m b (matMul_congr_right V t m m tf)) ?_
    unfold fractionalMove shear embed
    ipra_mat_expr [ub]

#print axioms transition_depth
#print axioms transition_respects

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
