import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianReport

/-! Choose a large Gaussian rate with a quadratic bonus on its real
coordinate. Moving the log scale to the slope of the bonus opens a
gap to every point with a sufficiently different real coordinate.
Both the gap and the window are independent of the grid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leads (C D x y u v : PTm n) :=
  le (score C D u y+u*u) (score C D x v+x*x)

def nearPeak (C D R V W x : PTm n) :=
  let a := num 4*R*C*D*W
  let b := num 4*R*(C*D+x)*V
  le b (a+D*V) ⋏ le a (b+D*V)

def rateSide (C D V W x v : PTm n) :=
  two*C*D*W*x+V*(ad D x*ad D x+v*v)

def rateGap (C D R V W x y u v : PTm n) :=
  le (two*R*R*rateSide C D V W u y+D*D*V)
    (two*R*R*rateSide C D V W x v)

theorem peak_center (C D R x : PTm n) :
    Γ ⊢[PRAAx] nearPeak C D R (C*D) (C*D+x) x := by
  unfold nearPeak
  exact .andI (by ipra_le!) (by ipra_le!)

/-- If the abscissas differ by at least 1/R the rates differ
by at least 1/(4 C R²) throughout the chosen window. -/
theorem peak_gap (C D R V W x y u v : PTm n)
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (near : Γ ⊢[PRAAx] nearPeak C D R V W x)
    (far : Γ ⊢[PRAAx] le (D+R*u) (R*x) ⋎ le (D+R*x) (R*u)) :
    Γ ⊢[PRAAx] rateGap C D R V W x y u v := by
  unfold leads score at h
  unfold nearPeak at near
  ipra_rcases near as ⟨lo,hi⟩
  unfold rateGap rateSide
  ipra_cases (le_total u x) as [a,b] with [h,lo,hi,far]
  · have e : le u x :: Γ ⊢[PRAAx] le (D+R*u) (R*x) := by
      ipra_cases far as [z,z'] with [a]
      · exact z
      · ipra_le sl z'+2*𝔞 R*sl a
    ipra_le 2*𝔞 R*𝔞 R*𝔞 V*sl h+𝔞 R*sl a*sl lo+𝔞 V*(2*𝔞 R*sl a+𝔞 D)*sl e
  · have e : le x u :: Γ ⊢[PRAAx] le (D+R*x) (R*u) := by
      ipra_cases far as [z,z'] with [b]
      · ipra_le sl z+2*𝔞 R*sl b
      · exact z'
    ipra_le 2*𝔞 R*𝔞 R*𝔞 V*sl h+𝔞 R*sl b*sl hi+𝔞 V*(2*𝔞 R*sl b+𝔞 D)*sl e

#print axioms peak_center
#print axioms peak_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
