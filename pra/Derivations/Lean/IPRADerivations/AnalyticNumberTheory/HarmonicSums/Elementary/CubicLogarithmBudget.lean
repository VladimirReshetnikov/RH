import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDyadicEndpoint
import IPRADerivations.Foundations.CubicQuotientBounds

/-! # A quadratic and cubic budget for the upper harmonic endpoint

For mesh at least 72 the upper endpoint is at most 13/18 times
the strict binary length. Its square costs at most 101 units out
of 192. The cube uses the same endpoint before integer rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget

open_ipra
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.StrictBinaryLength
  (strictBinaryLength strictBinaryLength_positive subst_strictBinaryLength)
open Harmonic (S)
open HarmonicUpper (sharp_log_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerator of the upper endpoint with denominator `B*F`. -/
def endpoint (B F b : PTm n) := B*monus (S (B*b) F) (S B F)+F

def denominator (B F m : PTm n) :=
  let V := B*F
  m*(V*V*V)

/-- Common numerator for the square, cube and six units of reserve. -/
def allowance (B F b m C K : PTm n) :=
  let U := endpoint B F b
  let V := B*F
  let d := strictBinaryLength b
  let W := C*(d*d)
  num 192*C*m*(V*U*U)+num 192*K*(U*U*U)+num 6*W*denominator B F m

ipra_subst endpoint [S,subst_ap2]
ipra_subst denominator
ipra_subst allowance [subst_endpoint,subst_denominator,subst_strictBinaryLength]

theorem endpoint_bound (B F b : PTm n) (mesh : Γ ⊢[PRAAx] le (num 72) B) :
    Γ ⊢[PRAAx] le (num 18*endpoint B F b) (num 13*strictBinaryLength b*(B*F)) := by
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 3))
  ipra_le [endpoint] 3*𝔞 B*sl (sharp_log_digits B F b) + 𝔞 F*sl mesh +
    𝔞 (B*F)*sl (strictBinaryLength_positive b)

theorem endpoint_square (B F b : PTm n) (mesh : Γ ⊢[PRAAx] le (num 72) B) :
    let U := endpoint B F b
    let V := B*F
    let d := strictBinaryLength b
    Γ ⊢[PRAAx] le (num 192*U*U) (num 101*(d*d)*(V*V)) := by
  intro U V d
  have h := endpoint_bound B F b mesh
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 26))
  ipra_le [U,V,d] 16*sl (Common.mul_le_mul h h) + 23*𝔞 (d*d*V*V)

/-- The scale identity allows the coefficient of the rounded cube to
be given with a different multiplication order. -/
theorem paid_at (B F b m k T C K A : PTm n)
    (mesh : Γ ⊢[PRAAx] le (num 72) B) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one F)
    (scale : Γ ⊢[PRAAx] A ≐ T*K) :
    let L := monus (S (B*b) F) (S B F)
    let d := strictBinaryLength b
    let W := C*(d*d)
    let R := denominator B F m
    let γ := upper A L F B m k
    Γ ⊢[PRAAx] le one R ⋏ le (T*allowance B F b m C K)
      (R*(num 107*(T*W)+num 192*k*γ)) := by
  intro L d W R γ
  let U := endpoint B F b
  let V := B*F
  have hv := Common.one_le_mul _ _ (le_trans (Common.one_le_succ (num 71)) mesh) hf
  have cube := Common.one_le_mul _ _ (Common.one_le_mul _ _ hv hv) hv
  have den := Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hk) cube
  have high : Γ ⊢[PRAAx] le (T*K*(U*U*U)) (m*k*(V*V*V)*γ) :=
    le_congr (congrMul scale (.eqRefl _)) (.eqRefl _)
      (le_of_lt (Division.lt_mul_succ_quo (x := A*(U*U*U)) (Common.pos_of_one_le den)))
  refine .andI (Common.one_le_mul _ _ hm cube) ?_
  ipra_le [allowance,denominator,U,V,R,W,d] 𝔞 (T*C*m*V)*sl (endpoint_square B F b mesh) + 192*sl high

theorem paid (B F b m k T C K : PTm n)
    (mesh : Γ ⊢[PRAAx] le (num 72) B) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one F) :
    let L := monus (S (B*b) F) (S B F)
    let d := strictBinaryLength b
    let W := C*(d*d)
    let R := denominator B F m
    let γ := upper (T*K) L F B m k
    Γ ⊢[PRAAx] le one R ⋏ le (T*allowance B F b m C K)
      (R*(num 107*(T*W)+num 192*k*γ)) :=
  paid_at B F b m k T C K (T*K) mesh hm hk hf (.eqRefl _)

#print axioms endpoint_bound
#print axioms endpoint_square
#print axioms paid_at
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget
