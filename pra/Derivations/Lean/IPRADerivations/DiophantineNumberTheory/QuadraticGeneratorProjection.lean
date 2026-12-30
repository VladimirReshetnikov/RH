import IPRADerivations.DiophantineNumberTheory.QuadraticGenerator
import IPRADerivations.DiophantineNumberTheory.SignedNilpotent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootPrecision

/-! # Evaluation at the complementary quadratic root

If r² − r + T vanishes modulo P, evaluating a+bβ at β = 1−r
intertwines multiplication by β with multiplication by 1−r.
When r is nilpotent, vanishing of this evaluation is preserved
in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (correction)
open SignedEuclidean (remainder quotient zero_of_multiple multiple_of_zero nilpotent_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def project (r : PTm n) (a b : ZT n) :=
  a - (ZT.ofNat r - ZT.ofNat one)*b

ipra_subst project [ZT.subst_sub,ZT.subst_ofNat,ZT.subst_mul]

theorem projection_step (T P r i : PTm n) (a b : ZT n)
    (hr : Γ ⊢[PRAAx] rem (r*r+T) P ≐ rem r P) :
    let z := project r (left T i a b) (right T i a b)
    Γ ⊢[PRAAx] ZT.eq (project r (left T (succ i) a b) (right T (succ i) a b))
      (z - ZT.ofNat r*z - ZT.ofNat P*correction P T r*right T i a b) := by
  have h := step (Γ := Γ) T i a b
  ipra_lc [project,correction] ZT.toZ_eq h.andE₁ + (1 - 𝔞 r) * ZT.toZ_eq h.andE₂ -
    ZT.toZ Γ (right T i a b) * natEq (Division.add_mul_eq_of_rem_eq hr)

theorem project_forward (T P r i : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] rem (r*r+T) P ≐ rem r P)
    (h : Γ ⊢[PRAAx] remainder (project r (left T i a b) (right T i a b)) P ≐ zero) :
    Γ ⊢[PRAAx] remainder (project r (left T (succ i) a b) (right T (succ i) a b)) P ≐ zero := by
  let q := quotient (project r (left T i a b) (right T i a b)) P
  refine zero_of_multiple (q - ZT.ofNat r*q - correction P T r*right T i a b) hp ?_
  ipra_zlc [q] projection_step T P r i a b hr + (1 - 𝔞 r) * multiple_of_zero hp h

theorem project_backward (T P r k i : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] rem (r*r+T) P ≐ rem r P)
    (hd : Γ ⊢[PRAAx] dvd P (pw r k))
    (h : Γ ⊢[PRAAx] remainder (project r (left T (succ i) a b) (right T (succ i) a b)) P ≐ zero) :
    Γ ⊢[PRAAx] remainder (project r (left T i a b) (right T i a b)) P ≐ zero := by
  let q := quotient (project r (left T (succ i) a b) (right T (succ i) a b)) P
  refine nilpotent_cancel P r k _ hp hd (zero_of_multiple (q + correction P T r*right T i a b) hp ?_)
  ipra_zlc [q] multiple_of_zero hp h - projection_step T P r i a b hr

#print axioms projection_step
#print axioms project_forward
#print axioms project_backward

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
