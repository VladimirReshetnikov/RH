import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameMaps

/-! # A rectangular shear in two systems of coordinates

The blocks of F and G transport a rectangle by L z Q. Embedding
the result in the second frame agrees with applying F and G to
the original embedded rectangle, up to the corner precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m b c r t l j P B C D U X Y Z V F G z y : PTm n}

theorem embed_transport (hp : Γ ⊢[PRAAx] prime p)
    (d : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (f : Γ ⊢[PRAAx] respects p k m t b V B F)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p z b r) :
    let H := embed B U z m b r
    let L := compress Y B F m c b
    let Q := compress U Z G m r t
    Γ ⊢[PRAAx] modAt p k (matMul (matMul F H m m m) G m m m)
      (embed X V (matMul L (matMul z Q b r t) c b t) m c t) m m := by
  unfold plane at d
  ipra_obtain ⟨_,iy,id,iv,_,_,_,_,part,_⟩ := d
  have a := stable_columns hp id part f.andE₂
  have h := stable_rows hp iy part g.andE₂
  have i := integralRect_matMul _ _ _ _ _ _ hp f.andE₁ ib
  have q := compress_integral hp iu id g.andE₁
  have s := leftAt hp (integralRect_matMul _ _ _ _ _ _ hp i iz) h
  have u := rightAt hp (rightAt hp (rightAt hp a iz) q) iv
  dsimp only
  refine transAt hp (congrAt hp s ?_ ?_) (congrAt hp u (matEq_refl _ _ _) ?_)
  · unfold embed
    ipra_mat_mul
  · ipra_mat_mul
  · unfold embed
    ipra_mat_mul

theorem cancel_conjugate (hp : Γ ⊢[PRAAx] prime p)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (fi : Γ ⊢[PRAAx] integralRect p F m m)
    (iz : Γ ⊢[PRAAx] integralRect p z m m)
    (gf : Γ ⊢[PRAAx] modAt p k (matMul G F m m m) (identityMat m) m m)
    (neg : Γ ⊢[PRAAx] modAt p k (matAdd y (matMul (matMul F z m m m) G m m m) m m)
      (zeroMat m m) m m) :
    Γ ⊢[PRAAx] modAt p k (matAdd (matMul y F m m m) (matMul F z m m m) m m) (zeroMat m m) m m ⋏
      modAt p k (matAdd (matMul z G m m m) (matMul G y m m m) m m) (zeroMat m m) m m := by
  have a := leftAt hp (integralRect_matMul _ _ _ _ _ _ hp fi iz) gf
  have h := rightAt hp gf (integralRect_matMul _ _ _ _ _ _ hp iz ig)
  have l := addAt hp (eqAt hp (matEq_refl (matMul y F m m m) m m)) (symmAt hp a)
  have r := addAt hp (symmAt hp h) (eqAt hp (matEq_refl (matMul G y m m m) m m))
  refine .andI (transAt hp (congrAt hp l ?_ (matEq_refl _ _ _)) (congrAt hp (rightAt hp neg fi) ?_ ?_))
    (transAt hp (congrAt hp r ?_ (matEq_refl _ _ _)) (congrAt hp (leftAt hp ig neg) ?_ ?_)) <;>
    ipra_mat_expr

#print axioms embed_transport
#print axioms cancel_conjugate

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
