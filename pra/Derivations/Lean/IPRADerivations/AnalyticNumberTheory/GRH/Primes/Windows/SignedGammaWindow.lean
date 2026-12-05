import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Powers
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.OrderCertificates

/-! The two tails in the signed Laplace window share a single polynomial
majorant. All grid coordinates and weights use a common denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindow

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerator of the moment kernel at the grid point `i / S`, scaled
by `S^(2*k)`. The factor `w` is the nonnegative exponential weight. -/
def kernelWeight (i S k w : PTm n) : PTm n := pw i k * pw S k * w

/-- Numerator of the tail weight `(1+u)*(1+u^(2*k))*exp(-u)` on
the same grid, scaled by one additional factor of `S`. -/
def tailWeight (i S k w : PTm n) : PTm n :=
  (S+i)*(pw S (k+k)+pw i (k+k))*w

/-- On either side of `[1/a,a]`, the same two powers dominate the moment. -/
theorem outside_power (a i S k : PTm n)
    (h : Γ ⊢[PRAAx] le (a*i) S ⋎ le (a*S) i) :
    Γ ⊢[PRAAx] le (pw a k*pw i k*pw S k) (pw S (k+k)+pw i (k+k)) := by
  refine .orE h ?_ ?_
  · have lo : (le (a*i) S :: Γ) ⊢[PRAAx] le (pw a k*pw i k) (pw S k) := le_congr (pw_mul_bases a i k) (.eqRefl _) (pw_le_pw k Prf.hyp0)
    exact le_trans (le_congr (.eqRefl _) (pw_add S k k).eqSymm (mul_le_mul_right (pw S k) lo))
      (le_add_right _ _)
  · have hi : (le (a*S) i :: Γ) ⊢[PRAAx] le (pw a k*pw S k) (pw i k) := le_congr (pw_mul_bases a S k) (.eqRefl _) (pw_le_pw k Prf.hyp0)
    have bound := mul_le_mul_right (pw i k) hi
    exact le_trans (le_congr (by ipra_ring) (pw_add i k k).eqSymm bound) (le_add_left _ _)

/-- Clearing denominators in the Laplace tail inequality for the growth
factor `1 + a^3*u` leaves the original moment and tail at the same node. -/
theorem outside_kernel (a i S k w : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] le (a*i) S ⋎ le (a*S) i) :
    Γ ⊢[PRAAx] le ((S+pw a (num 3)*i)*pw a k*kernelWeight i S k w)
      (pw a (num 3)*tailWeight i S k w) := by
  let t := pw a (num 3)
  have ht : Γ ⊢[PRAAx] le one t := le_congr (pw_zero a) (.eqRefl _) (pw_le_pw_exp ha (zero_le _))
  have grow : Γ ⊢[PRAAx] le (S+t*i) (t*(S+i)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (t*i) (mul_le_mul_right S ht))
  have weighted := mul_le_mul_right w (Common.mul_le_mul grow (outside_power a i S k h))
  exact le_congr (by unfold kernelWeight; ipra_ring)
    (by unfold tailWeight; ipra_ring) weighted

/-- The two signed remainders incur a single tail payment with
coefficient `C*(U+c)` when their place ratio is `c/U`. The estimates
on the separate remainders use only the needed sign on each. -/
theorem signed_tail_row (a i S k w C U c fpos fneg gpos gneg : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (outside : Γ ⊢[PRAAx] le (a*i) S ⋎ le (a*S) i)
    (hf : Γ ⊢[PRAAx] le fneg (fpos+C*(S+pw a (num 3)*i)))
    (hg : Γ ⊢[PRAAx] le gpos (gneg+C*(S+pw a (num 3)*i))) :
    let K := pw a k*kernelWeight i S k w
    Γ ⊢[PRAAx] le ((U*fneg+c*gpos)*K)
      ((U*fpos+c*gneg)*K+C*(U+c)*pw a (num 3)*tailWeight i S k w) := by
  intro K
  let growth := S+pw a (num 3)*i
  have combined : Γ ⊢[PRAAx] le (U*fneg+c*gpos) (U*fpos+c*gneg+C*(U+c)*growth) :=
    le_congr (.eqRefl _) (by unfold growth; ipra_ring)
      (add_le_add₂ (mul_le_mul_left U hf) (mul_le_mul_left c hg))
  have charge : Γ ⊢[PRAAx] le ((C*(U+c)*growth)*K) (C*(U+c)*pw a (num 3)*tailWeight i S k w) :=
    le_congr (by unfold growth K; ipra_ring) (by ipra_ring)
      (mul_le_mul_left (C*(U+c)) (outside_kernel a i S k w ha outside))
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right K combined))
    (add_le_add_left ((U*fpos+c*gneg)*K) charge)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindow
