import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneActions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlag

/-! # Uniqueness of a projector plane to full precision

For N = 2e+k the ordinary plane estimates give UX ≡ 0 to e+k digits.
The two stronger corner estimates let us use this first bound on both
sides of UAX. This recovers all N digits after cancelling p^e. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m b r c t B C D U X Y Z V A : PTm n}

theorem strongPlane.mixed_corner (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m c)
    (ux : Γ ⊢[PRAAx] bound p (matMul U X r m c) r c (ZT.ofNat e)) :
    Γ ⊢[PRAAx] bound p (matMul (matMul U A r m m) X r m c) r c (ZT.ofNat (e+(e+(e+k)))) := by
  dsimp only [strongPlane,plane] at f
  ipra_obtain ⟨_,ic,id,_,_,_,_,_,part,_,ua⟩ := f.andE₁
  have row := rightAt hp (stable_rows hp ic part f.andE₂) ix
  refine from_difference hp row (of_equal hp (matMul_assoc _ _ _ _ _ _ _)
    (change_bound ?_ (product hp (integral_right hp ua id) ux)))
  unfold ZT.eq
  ipra_ring

/-- The columns of either strong plane lie in the other to precision 2e+k.
The two presentations may have different block sizes. -/
theorem strongPlane.pairing (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (g : Γ ⊢[PRAAx] strongPlane p e k A m c t X Y Z V) :
    Γ ⊢[PRAAx] bound p (matMul U X r m c) r c (ZT.ofNat (e+(e+k))) := by
  let N := e+(e+k)
  dsimp only [strongPlane,plane] at f g
  ipra_obtain ⟨_,_,_,iu,_,_,_,_,_,_,ua⟩ := f.andE₁
  ipra_obtain ⟨ix,iy,iz,_,yx,_,_,_,part',ax,_⟩ := g.andE₁
  have ux := bound_lower_nat (le_add_right e k) (vanish_pairing hp iu ix ua ax)
  have high := strongPlane.mixed_corner hp f ix ux
  -- UAX ≡ UX(YAX), whose difference from p^e UX is (UX)Y(AX − p^e X).
  have col := leftAt hp iu (stable_columns hp iz part' g.andE₂)
  have h := transfer hp (of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) high) col
  have cmp : Γ ⊢[PRAAx] modAt p (e+N)
      (matMul U (matMul X (compress Y X A m c c) m c c) r m c)
      (scaleMat (natCode (pw p e)) (matMul U X r m c) r c) r c := by
    refine of_equal hp ?_ (change_bound ?_ (product hp ux (leftAt hp iy ax)))
    · unfold compress
      ipra_mat_expr [yx]
    · unfold ZT.eq N
      ipra_ring
  exact cancel_power_bound (e := e) hp (transfer hp h cmp)

#print axioms strongPlane.mixed_corner
#print axioms strongPlane.pairing

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
