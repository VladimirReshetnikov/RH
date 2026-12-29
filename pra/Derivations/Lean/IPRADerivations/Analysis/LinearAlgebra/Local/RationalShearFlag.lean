import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearNeighborhood
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlanePairing
import IPRADerivations.Core.Conjunction

/-! # A projector plane with one extra block of precision

For an approximate projector A of scale p^e set N = 2e+k.
The two frame congruences at N are supplemented by a lower left
block bound at N+e. Taking the Smith cut one step deeper gives
all three bounds at once. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress subst_compress)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k A K m b r B C D U : PTm n}

def strongPlane (p e k A m b r B C D U : PTm n) :=
  let N := e+(e+k)
  plane p e k A m b r B C D U ⋏ bound p (compress U B A m r b) r b (ZT.ofNat (e+N))

ipra_subst strongPlane [subst_plane,subst_bound,subst_compress]

theorem strongPlane.of_deeper (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] plane p e (e+k) A m b r B C D U) :
    Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U := by
  dsimp only [plane] at f
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,cd,ub,part,ab,ua⟩ := f
  have lt := le_add_left (Γ := Γ) (e+(e+k)) e
  refine .andI ?_ (integral_right hp ua ib)
  dsimp only [plane]
  exact ipra_and [ib,ic,id,iu,cb,ud,cd,ub,part,lowerAt lt ab,bound_lower_nat lt ua]

theorem strongPlane.corner (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (comm : Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A K m m m) (matMul K A m m m) m m) :
    Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (e+k)) := by
  dsimp only [strongPlane,plane] at f
  ipra_obtain ⟨ib,_,_,iu,_,_,_,_,_,ab,ua⟩ := f.andE₁
  exact of_equal hp (matMul_assoc _ _ _ _ _ _ _) (invariant_plane hp ik iu ib comm ua ab)

#print axioms strongPlane.of_deeper
#print axioms strongPlane.corner

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
