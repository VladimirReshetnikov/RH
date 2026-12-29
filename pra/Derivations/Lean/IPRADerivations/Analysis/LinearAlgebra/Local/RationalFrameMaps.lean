import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame

/-! # Inverses and intertwining equations in two local frames

A map from the second frame to the first is required to preserve
the chosen columns at the working precision. No equality between
the corresponding widths is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress subst_compress)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m b c r t e i A l j P B C D U X Y Z V F G K L : PTm n}

def respects (p k m r c U X G : PTm n) :=
  integralRect p G m m ⋏ bound p (compress U X G m r c) r c (ZT.ofNat k)

ipra_subst respects [subst_integralRect,subst_bound,subst_compress]

theorem inverse_blocks (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (f : Γ ⊢[PRAAx] respects p k m t b V B F)
    (inv : Γ ⊢[PRAAx] modAt p k (matMul G F m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p k (matMul (compress C X G m b c) (compress Y B F m c b) b c b)
      (identityMat b) b b ⋏
      modAt p k (matMul (compress U Z G m r t) (compress V D F m t r) r t r)
        (identityMat r) r r := by
  unfold plane at x y
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,_⟩ := x
  ipra_obtain ⟨_,iy,iz,_,_,_,_,_,part,_⟩ := y
  exact .andI
    (transAt hp (top_composition hp ic g.andE₁ iz part f.andE₂) (compressed_identity hp ic ib cb inv))
    (transAt hp (bottom_composition hp id f.andE₁ iy part g.andE₂) (compressed_identity hp iu id ud inv))

theorem intertwining_blocks (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (left : Γ ⊢[PRAAx] respects p k m r b U B K)
    (right : Γ ⊢[PRAAx] respects p k m t c V X L)
    (act : Γ ⊢[PRAAx] modAt p k (matMul K G m m m) (matMul G L m m m) m m) :
    let W := compress C X G m b c
    let T := compress U Z G m r t
    Γ ⊢[PRAAx] modAt p k (matMul (compress C B K m b b) W b b c)
      (matMul W (compress Y X L m c c) b c c) b c ⋏
      modAt p k (matMul (compress U D K m r r) T r r t)
        (matMul T (compress V Z L m t t) r t t) r t := by
  unfold plane at x y
  ipra_obtain ⟨_,ic,id,iu,_,_,_,_,px,_⟩ := x
  ipra_obtain ⟨ix,iy,iz,_,_,_,_,_,py,_⟩ := y
  have a := top_composition hp ic left.andE₁ id px g.andE₂
  have b := top_composition hp ic g.andE₁ iz py right.andE₂
  have c := bottom_composition hp iz g.andE₁ ic px left.andE₂
  have d := bottom_composition hp iz right.andE₁ iy py g.andE₂
  exact .andI
    (transAt hp a (transAt hp (compress_at hp ic ix act) (symmAt hp b)))
    (transAt hp c (transAt hp (compress_at hp iu iz act) (symmAt hp d)))

#print axioms inverse_blocks
#print axioms intertwining_blocks

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
