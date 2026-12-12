import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianRates

/-! A small rational change to the Gaussian parameter breaks all
ties on a grid at once. The integer part of the score is compared
first. The fractional part then orders distinct abscissas without
reversing any strict comparison of the integer parts. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (D : PTm n) := num 4*D

def denominator (D : PTm n) := two*D*scale D

def tilt (C D : PTm n) := C*denominator D+one

/-- Compare the integer parts after moving both ordinate squares
to the opposite side. -/
def score (C D x v : PTm n) := two*D*C*x+(ad D x*ad D x+v*v)

def beats (C D x y u v : PTm n) :=
  lt (score C D x v) (score C D u y) ⋎
    (le (score C D x v) (score C D u y) ⋏ lt x u)

private theorem orient (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] lt x u) :
    Γ ⊢[PRAAx] beats C D x y u v ⋎ beats C D u v x y := by
  ipra_cases (lt_or_le (score C D u y) (score C D x v)) as [a,b] with [h]
  · exact .orI₂ (.orI₁ a)
  · exact .orI₁ (.orI₂ (.andI b h))

private theorem tie (C D x y v : PTm n) (h : Γ ⊢[PRAAx] lt v y) :
    Γ ⊢[PRAAx] beats C D x y x v := by
  refine .orI₁ ?_
  unfold score
  ipra_le (𝔞 y+𝔞 v+1)*sl h+2*𝔞 v

/-- The choice of orientation does not use the dilation. -/
theorem compare_scores (C D x y u v : PTm n) :
    Γ ⊢[PRAAx] (x ≐ u ⋏ y ≐ v) ⋎
      (beats C D x y u v ⋎ beats C D u v x y) := by
  ipra_cases (eq_or_ne x u) as [same,dx]
  · ipra_cases (eq_or_ne y v) as [hit,dy] with [same]
    · exact .orI₁ (.andI same hit)
    refine .orI₂ ?_
    ipra_rw [same]
    ipra_cases (Order.lt_or_gt_of_ne dy) as [a,b]
    · exact .orI₂ (tie _ _ _ _ _ a)
    · exact .orI₁ (tie _ _ _ _ _ b)
  refine .orI₂ ?_
  ipra_cases (Order.lt_or_gt_of_ne dx) as [a,b]
  · exact orient _ _ _ _ _ _ a
  · exact .orE (orient C D u v x y b) (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0)

/-- On |W/V − 1| ≤ 1/(2A) the lower bound is 1/(2AD)
in the original rate, with A = tilt C D. -/
def gap (C D W V x y u v : PTm n) :=
  le (two*tilt C D*W*x+two*scale D*V*(ad D x*ad D x+v*v)+V)
    (two*tilt C D*W*u+two*scale D*V*(ad D u*ad D u+y*y))

theorem score_gap (C D W V x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le x (two*D))
    (lo : Γ ⊢[PRAAx] le (two*tilt C D*V) (two*tilt C D*W+V))
    (hi : Γ ⊢[PRAAx] le (two*tilt C D*W) (two*tilt C D*V+V))
    (h : Γ ⊢[PRAAx] beats C D x y u v) :
    Γ ⊢[PRAAx] gap C D W V x y u v := by
  unfold gap
  unfold beats score at h
  unfold tilt denominator scale at lo hi ⊢
  ipra_cases h as [strict,weak] with [lo,hi,hd,hx]
  · ipra_le 8*𝔞 D*𝔞 V*sl strict + 𝔞 u*sl lo + 𝔞 x*sl hi +
      𝔞 V*(𝔞 u+3*sl hx+sl hd+𝔞 D)
  ipra_rcases weak as ⟨c,d⟩
  ipra_le 8*𝔞 D*𝔞 V*sl c + (sl d+1)*sl lo + 𝔞 V*sl d

#print axioms compare_scores
#print axioms score_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
