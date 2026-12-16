import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedSide
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonLabel
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugePair

/-! # Bounds on the label and discriminant of two near cuts

Each side supplies its own denominator and cleared weight. The gain
controls the pair once the number of common blocks bounds the label. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalIndependentColumns (nullity)
open RationalMatrixTraceAndProjectors (matSub)

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {l M N n f P H U V J O b j t e τ σ T i k D : PTm a}

def Cut.near (x : Cut a) (l n f : PTm a) :=
  let cap := pw l (num 270*pw n two*f)
  le x.rank n ⋏ le x.term cap ⋏ le x.minor cap

theorem Side.near_gauge (x : Side a)
    (h : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (hx : Γ ⊢[PRAAx] x.cut.near l n f) :
    Γ ⊢[PRAAx] localGauge l M N n f T (x.cut.gauge M N f)
      x.cut.rank x.cut.index (x.cut.maximum N f) := by
  unfold valid at h
  ipra_rcases h as ⟨_,_,_,_,_,hi,scale,_⟩
  exact local_of_norms M N hx.andE₁ hi hx.andE₂.andE₁ hx.andE₂.andE₂ scale

theorem Side.near_bounds (x y : Side a) (p : Γ ⊢[PRAAx] parameters l M N n f)
    (left : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f)
    (hx : Γ ⊢[PRAAx] x.cut.near l n f) (hy : Γ ⊢[PRAAx] y.cut.near l n f)
    (ht : Γ ⊢[PRAAx] le one T) (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*i)
    (hd : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] gain D (x.cut.gauge M N f) (y.cut.gauge M N f) T
      (pw M (monus k i*f)) (pw two (monus k i*f))) :
    Γ ⊢[PRAAx] le (monus (monus k one) (quo x.cut.p (two*f))) (pw n (num 3)) ⋏
      le D (pw (pw l (pw n (num 3)*f)) two) := by
  have label := x.cut.label_bound k p.andE₂.andE₂.andE₁ left.andE₁ left.andE₂.andE₁ rows ker
  exact pair_bounds p (x.near_gauge left hx) (y.near_gauge right hy) hd ht g label

#print axioms Side.near_gauge
#print axioms Side.near_bounds

end LeanProofs.IPRA.Analysis.PairedDiscriminants
