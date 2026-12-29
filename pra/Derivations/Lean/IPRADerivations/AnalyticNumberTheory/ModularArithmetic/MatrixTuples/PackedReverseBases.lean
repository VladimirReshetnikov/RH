import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameReversal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransportLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReverseBases

/-! # The transition blocks used by the reverse move

The actual reverse basis changes reduce to the old transitions
modulo p. The two blocks used by the word maps agree at p^(a+1),
so no information about the solution is lost. -/

set_option autoImplicit false
set_option maxHeartbeats 1940000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k a m b c r t e i A l j P B C D U X Y Z V F G z : PTm n}

def liftedMove (p a m b r B U z : PTm n) :=
  fractionalMove p a B U (rationalLift (pw p (a+one)) b r z) m b r

ipra_subst liftedMove [subst_fractionalMove,subst_rationalLift,subst_ap2]

theorem packedBlock_eq (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (ix : Γ ⊢[PRAAx] integralRect p X m c)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (fi : Γ ⊢[PRAAx] integralRect p F m m)
    (h : Γ ⊢[PRAAx] modAt p k (compress C X G m b c) (compress C X F m b c) b c) :
    Γ ⊢[PRAAx] packedBlock p k C X G m b c ≐ packedBlock p k C X F m b c :=
  localPack_eq_of_modAt hp (compress_integral hp ic ix ig) (compress_integral hp ic ix fi) h

theorem packed_reverse_bases (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p (a+(a+one)) m r c U X G)
    (f : Γ ⊢[PRAAx] respects p (a+(a+one)) m t b V B F)
    (gf : Γ ⊢[PRAAx] modAt p (a+one) (matMul G F m m m) (identityMat m) m m)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p (a+one)) b r)) :
    let k := a+one
    let y := reverseWord (pw p k) c b r t (packedBlock p k Y B F m c b) z (packedBlock p k U Z G m r t)
    let M := liftedMove p a m b r B U z
    let N := liftedMove p a m c t X V y
    let H := crossMinus M G N m
    let J := crossPlus N F M m
    Γ ⊢[PRAAx] respects p (a+k) m r c U X H ⋏ respects p (a+k) m t b V B J ⋏
      modAt p one H G m m ⋏ modAt p one J F m m ⋏
      packedBlock p k C X H m b c ≐ packedBlock p k C X G m b c ⋏
      packedBlock p k V D J m t r ≐ packedBlock p k V D F m t r := by
  intro k y M N H J
  have lhs := u
  have rhs := v
  unfold plane at lhs rhs
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := lhs
  ipra_obtain ⟨ix,_,_,iv,_⟩ := rhs
  have le := le_add_left (Γ := Γ) k a
  have neg := transported_opposite hp (le_add_left one a) v (respects_lower le g)
    (respects_lower le f) ib iu hz
  ipra_obtain ⟨h,j,hg,jf,top,bot⟩ := reverse_bases hp u v g f gf
    (integral_rationalLift (pw p k) b r z hp) (integral_rationalLift (pw p k) c t y hp) neg
  exact ipra_and [h,j,hg,jf,packedBlock_eq hp ic ix h.andE₁ g.andE₁ top,
    packedBlock_eq hp iv id j.andE₁ f.andE₁ bot]

#print axioms packedBlock_eq
#print axioms packed_reverse_bases

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
