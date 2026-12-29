import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalCompression
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameMaps

/-! # Rectangular changes of frame at a prime power

The packed top and bottom blocks of a transition inherit its
inverse identities and intertwine the two packed actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matMul identityMat integralRect integralRect_matMul)
open RationalMatrixValuation (modAt)
open RationalRadicalConjugacy (compress subst_compress)
open RationalSlicedFrame (plane respects inverse_blocks intertwining_blocks compress_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m b c r t e i A l j P B C D U X Y Z V F G K L : PTm n}

def packedBlock (p k Y X G m b c : PTm n) :=
  localPack p k b c (compress Y X G m b c)

ipra_subst packedBlock [subst_localPack,subst_compress]

theorem localPack_intertwining (hp : Γ ⊢[PRAAx] prime p)
    (ig : Γ ⊢[PRAAx] integralRect p G b c)
    (ik : Γ ⊢[PRAAx] integralRect p K b b) (il : Γ ⊢[PRAAx] integralRect p L c c)
    (act : Γ ⊢[PRAAx] modAt p k (matMul K G b b c) (matMul G L b c c) b c) :
    let R := localPack p k b c G
    Γ ⊢[PRAAx] mul (pw p k) b b c (localPack p k b b K) R ≐
      mul (pw p k) b c c R (localPack p k c c L) :=
  ipra_chain [← localPack_mul k hp ik ig, localPack_eq_of_modAt hp
    (integralRect_matMul _ _ _ _ _ _ hp ik ig) (integralRect_matMul _ _ _ _ _ _ hp ig il) act,
    localPack_mul k hp ig il]

theorem packedBlock_inverse (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (f : Γ ⊢[PRAAx] respects p k m t b V B F)
    (inv : Γ ⊢[PRAAx] modAt p k (matMul G F m m m) (identityMat m) m m) :
    let M := pw p k
    Γ ⊢[PRAAx] mul M b c b (packedBlock p k C X G m b c) (packedBlock p k Y B F m c b) ≐ unit M b ⋏
      mul M r t r (packedBlock p k U Z G m r t) (packedBlock p k V D F m t r) ≐ unit M r := by
  have h := inverse_blocks hp x y g f inv
  unfold plane at x y
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := x
  ipra_obtain ⟨ix,iy,iz,iv,_⟩ := y
  exact .andI
    (localPack_section hp hk (compress_integral hp ic ix g.andE₁) (compress_integral hp iy ib f.andE₁) h.andE₁)
    (localPack_section hp hk (compress_integral hp iu iz g.andE₁) (compress_integral hp iv id f.andE₁) h.andE₂)

theorem packedBlock_intertwining (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (left : Γ ⊢[PRAAx] respects p k m r b U B K)
    (right : Γ ⊢[PRAAx] respects p k m t c V X L)
    (act : Γ ⊢[PRAAx] modAt p k (matMul K G m m m) (matMul G L m m m) m m) :
    let M := pw p k
    let H := packedBlock p k C X G m b c
    let J := packedBlock p k U Z G m r t
    Γ ⊢[PRAAx] mul M b b c (packedBlock p k C B K m b b) H ≐
      mul M b c c H (packedBlock p k Y X L m c c) ⋏
      mul M r r t (packedBlock p k U D K m r r) J ≐
        mul M r t t J (packedBlock p k V Z L m t t) := by
  have h := intertwining_blocks hp x y g left right act
  unfold plane at x y
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := x
  ipra_obtain ⟨ix,iy,iz,iv,_⟩ := y
  exact .andI
    (localPack_intertwining hp (compress_integral hp ic ix g.andE₁)
      (compress_integral hp ic ib left.andE₁) (compress_integral hp iy ix right.andE₁) h.andE₁)
    (localPack_intertwining hp (compress_integral hp iu iz g.andE₁)
      (compress_integral hp iu id left.andE₁) (compress_integral hp iv iz right.andE₁) h.andE₂)

#print axioms localPack_intertwining
#print axioms packedBlock_inverse
#print axioms packedBlock_intertwining

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
