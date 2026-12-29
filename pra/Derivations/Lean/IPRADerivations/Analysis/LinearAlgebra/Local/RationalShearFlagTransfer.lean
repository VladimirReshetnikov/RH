import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlagUniqueness

/-! # Independence of the choice of projector frame

Suppose one frame works for A and A′. Every other strong frame
for A then works for A′ as well, provided A′ is integral.
The argument first transports the two ordinary congruences.
For the sharper corner estimate use that A′ X itself is divisible
by pᵉ, so even the error in changing the output rows has enough
precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 23900

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m b r c t B C D U X Y Z V A A' : PTm n}

theorem strongPlane.columns (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ix : Γ ⊢[PRAAx] integralRect p X m c)
    (ux : Γ ⊢[PRAAx] bound p (matMul U X r m c) r c (ZT.ofNat (e+(e+k)))) :
    Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A X m m c)
      (scaleMat (natCode (pw p e)) X m c) m c := by
  dsimp only [strongPlane,plane] at f
  ipra_obtain ⟨_,ic,id,_,_,_,_,_,part,ab,_⟩ := f.andE₁
  have hx : Γ ⊢[PRAAx] modAt p (e+(e+k)) X (matMul B (matMul C X b m c) m b c) m c := by
    refine congrAt hp (stable_columns (K := identityMat m) hp id part (of_equal hp ?_ ux))
      (matEq_symm (matMul_id_left _ _ _)) ?_
    all_goals unfold compress
    all_goals ipra_mat_expr
  refine transAt hp (leftAt hp ia hx) (transAt hp ?_ (symmAt hp (scaleAt _ hp hx)))
  refine congrAt hp (rightAt hp ab (integralRect_matMul _ _ _ _ _ _ hp ic ix)) ?_ ?_
  all_goals ipra_mat_expr

theorem strongPlane.change (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (g : Γ ⊢[PRAAx] strongPlane p e k A m c t X Y Z V)
    (f' : Γ ⊢[PRAAx] strongPlane p e k A' m b r B C D U)
    (ia : Γ ⊢[PRAAx] integralRect p A' m m) :
    Γ ⊢[PRAAx] strongPlane p e k A' m c t X Y Z V := by
  have ux := strongPlane.pairing hp f g
  have vb := strongPlane.pairing hp g f
  dsimp only [strongPlane,plane] at g f'
  ipra_obtain ⟨ix,iy,iz,iv,yx,vz,yz,vx,part',_,_⟩ := g.andE₁
  ipra_obtain ⟨_,ic,id,_,_,_,_,_,part,_,ua⟩ := f'.andE₁
  have ax := strongPlane.columns hp f' ia ix ux
  have row : Γ ⊢[PRAAx] modAt p (e+(e+k)) V (matMul (matMul V D t m r) U t r m) t m := by
    refine congrAt hp (stable_rows (K := identityMat m) hp ic part (of_equal hp ?_ vb))
      (matEq_symm (matMul_id_right _ _ _)) ?_
    all_goals unfold compress
    all_goals ipra_mat_expr
  have vd := integralRect_matMul _ _ _ _ _ _ hp iv id
  have va := from_difference hp (rightAt hp row ia)
    (of_equal hp (matMul_assoc _ _ _ _ _ _ _) (integral_left hp vd ua))
  refine .andI (ipra_and [ix,iy,iz,iv,yx,vz,yz,vx,part',ax,va]) ?_
  have small := le_add_right (Γ := Γ) e (e+k)
  have uax := strongPlane.mixed_corner hp f' ix (bound_lower_nat small ux)
  have h := scaled_bound e hp ix
  ipra_rw [pPow_code] at h using [subst_bound,subst_scaleMat]
  have entry := from_difference hp (lowerAt small ax) h
  have error := product hp row entry
  refine of_equal hp ?_ (sum_bound hp (integral_left hp vd uax) (change_bound ?_ error))
  · unfold compress
    ipra_mat_expr
  · unfold ZT.eq
    ipra_ring

#print axioms strongPlane.columns
#print axioms strongPlane.change

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
