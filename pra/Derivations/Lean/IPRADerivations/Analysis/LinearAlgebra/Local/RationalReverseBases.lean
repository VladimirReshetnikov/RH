import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCrossedShears
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneLabel
import IPRADerivations.Core.Conjunction

/-! # Precision of the transition for a reversed shear

If the two embedded parameters cancel after transport, the
reverse changes of basis are integral. Their reductions agree
with the original transitions. Their diagonal blocks agree at
the larger precision needed for the next move. -/

set_option autoImplicit false
set_option maxHeartbeats 1690000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a k h m b c r t e i A l j P B C D U X Y Z V F G z y : PTm n}

theorem respects_lower (le : Γ ⊢[PRAAx] le k h)
    (g : Γ ⊢[PRAAx] respects p h m r c U X G) :
    Γ ⊢[PRAAx] respects p k m r c U X G :=
  .andI g.andE₁ (bound_mono (le_congr (add_zero _).eqSymm (add_zero _).eqSymm le) g.andE₂)

theorem reverse_bases (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p (a+(a+k)) m r c U X G)
    (f : Γ ⊢[PRAAx] respects p (a+(a+k)) m t b V B F)
    (gf : Γ ⊢[PRAAx] modAt p (a+k) (matMul G F m m m) (identityMat m) m m)
    (iz : Γ ⊢[PRAAx] integralRect p z b r) (iy : Γ ⊢[PRAAx] integralRect p y c t)
    (neg : Γ ⊢[PRAAx] modAt p (a+k)
      (matAdd (embed X V y m c t) (matMul (matMul F (embed B U z m b r) m m m) G m m m) m m)
      (zeroMat m m) m m) :
    let M := fractionalMove p a B U z m b r
    let N := fractionalMove p a X V y m c t
    let H := crossMinus M G N m
    let J := crossPlus N F M m
    Γ ⊢[PRAAx] respects p (a+(a+k)) m r c U X H ⋏ respects p (a+(a+k)) m t b V B J ⋏
      modAt p k H G m m ⋏ modAt p k J F m m ⋏
      modAt p (a+k) (compress C X H m b c) (compress C X G m b c) b c ⋏
      modAt p (a+k) (compress V D J m t r) (compress V D F m t r) t r := by
  unfold plane at u v
  ipra_obtain ⟨ib,_,_,iu,cb,ud,_,ub,_⟩ := u
  ipra_obtain ⟨ix,_,_,iv,_,_,_,vx,_⟩ := v
  have pair := cancel_conjugate hp g.andE₁ f.andE₁ (embed_integral hp ib iu iz) gf neg
  have j := (crossed_shears hp f.andE₁ ix iu iy iz f.andE₂ pair.andE₁).andE₁
  have h := (crossed_shears hp g.andE₁ ib iv iz iy g.andE₂ pair.andE₂).andE₂
  ipra_obtain ⟨top,bot,low,low'⟩ := crossed_blocks hp iz y ub vx cb ud g.andE₂ f.andE₂
  exact ipra_and [.andI h.andE₁ (of_equal hp low g.andE₂),.andI j.andE₁ (of_equal hp low' f.andE₂),
    h.andE₂,j.andE₂,top,bot]

#print axioms respects_lower
#print axioms reverse_bases

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
