import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.CubicLogarithmBudget

/-! # Comparing the logarithmic budget at two upper endpoints

Allow the new endpoint to exceed the old one by `1/192`.
The square costs at most two units of reserve and the cube at
most three, leaving one unit on the new denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget

open_ipra
open LeanProofs.IPRA.Foundations.StrictBinaryLength
  (strictBinaryLength strictBinaryLength_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def volume (m v : PTm n) := m*(v*v*v)

def cost (u v m C K : PTm n) := num 192*C*m*(v*u*u)+num 192*K*(u*u*u)

ipra_subst volume
ipra_subst cost

/-- Factor the differences of squares and cubes on a common scale.
Neither estimate requires an ordering of the two endpoints. -/
private theorem increments (a b d D : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] le a (d*D)) (hb : Γ ⊢[PRAAx] le b (d*D))
    (gap : Γ ⊢[PRAAx] le (num 192*a) (num 192*b+D)) :
    Γ ⊢[PRAAx] le (num 192*a*a) (num 192*b*b+two*d*d*D*D) ⋏
      le (num 192*a*a*a) (num 192*b*b*b+num 3*d*d*D*D*D) := by
  refine .andI ?_ ?_
  · ipra_le 𝔞 (a+b)*sl gap + 𝔞 D*sl ha + 𝔞 D*sl hb + 2*𝔞 (d*D*D)*sl hd
  · ipra_le 𝔞 (a*a+a*b+b*b)*sl gap + 𝔞 D*sl (Common.mul_le_mul ha ha) +
      𝔞 D*sl (Common.mul_le_mul ha hb) + 𝔞 D*sl (Common.mul_le_mul hb hb)

theorem compare_upper (u v U V m C K d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hK : Γ ⊢[PRAAx] le K (m*C))
    (sharp : Γ ⊢[PRAAx] le (num 18*U) (num 13*d*V))
    (gap : Γ ⊢[PRAAx] le (num 192*u*V) (num 192*U*v+v*V)) :
    let W := C*(d*d)
    let r := volume m v
    let R := volume m V
    Γ ⊢[PRAAx] le (R*(cost u v m C K+W*r)) (r*(cost U V m C K+num 6*W*R)) := by
  intro W r R
  let D := v*V
  have ha : Γ ⊢[PRAAx] le (u*V) (d*D) := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 575))
    ipra_le [D] 3*sl gap + 32*𝔞 v*sl sharp + 3*𝔞 D*sl hd + 157*𝔞 (d*D)
  have hb : Γ ⊢[PRAAx] le (U*v) (d*D) := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 17))
    ipra_le [D] 𝔞 v*sl sharp + 5*𝔞 (d*D)
  have inc := increments (u*V) (U*v) d D hd ha hb
    (le_congr (mul_assoc _ _ _) (congrAdd (mul_assoc _ _ _) (.eqRefl _)) gap)
  ipra_le [cost,volume,W,r,R,D] 𝔞 (C*m*m*D)*sl inc.andE₁ + 𝔞 (K*m)*sl inc.andE₂ +
    3*𝔞 (d*d*m*D*D*D)*sl hK

theorem allowance_of_endpoint (B F b m C K u v : PTm n)
    (mesh : Γ ⊢[PRAAx] le (num 72) B) (hK : Γ ⊢[PRAAx] le K (m*C))
    (gap : Γ ⊢[PRAAx] le (num 192*u*(B*F)) (num 192*endpoint B F b*v+v*(B*F))) :
    let d := strictBinaryLength b
    let W := C*(d*d)
    let r := volume m v
    Γ ⊢[PRAAx] le (denominator B F m*(cost u v m C K+W*r)) (r*allowance B F b m C K) :=
  compare_upper u v (endpoint B F b) (B*F) m C K (strictBinaryLength b)
    (strictBinaryLength_positive b) hK (endpoint_bound B F b mesh) gap

#print axioms compare_upper
#print axioms allowance_of_endpoint

end LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget
