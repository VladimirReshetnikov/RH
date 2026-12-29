import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlagTransfer

/-! # Finite precision and simultaneous choice of projector planes

The stronger condition only depends on the projector modulo p^(3e+k).
If two integral projectors have a common strong plane, they admit
exactly the same frames, including frames of other proposed widths.
Thus a search in a fixed order gives the same result for both. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 20200

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m b r c t B C D U X Y Z V A A' : PTm n}

theorem strongPlane.congr (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (h : Γ ⊢[PRAAx] modAt p (e+(e+(e+k))) A A' m m) :
    Γ ⊢[PRAAx] strongPlane p e k A' m b r B C D U := by
  dsimp only [strongPlane,plane] at f ⊢
  ipra_obtain ⟨g,low⟩ := f
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,cd,ub,part,ab,ua⟩ := g
  have q := lowerAt (le_add_left _ e) h
  refine .andI ?_ (transfer hp low (compress_at hp iu ib h))
  exact ipra_and [ib,ic,id,iu,cb,ud,cd,ub,part,
    transAt hp (symmAt hp (rightAt hp q ib)) ab,transfer hp ua (leftAt hp iu q)]

theorem strongPlane.same_frames (c t X Y Z V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ia' : Γ ⊢[PRAAx] integralRect p A' m m)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (f' : Γ ⊢[PRAAx] strongPlane p e k A' m b r B C D U) :
    Γ ⊢[PRAAx] Fm.iff (strongPlane p e k A m c t X Y Z V) (strongPlane p e k A' m c t X Y Z V) :=
  .andI (.impI (strongPlane.change hp.wk f.wk .hyp0 f'.wk ia'.wk))
    (.impI (strongPlane.change hp.wk f'.wk .hyp0 f.wk ia.wk))

#print axioms strongPlane.congr
#print axioms strongPlane.same_frames

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
