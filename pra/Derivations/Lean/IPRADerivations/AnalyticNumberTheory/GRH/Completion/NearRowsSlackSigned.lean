import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsSlack

/-! A one-sided error estimate for each constituent of the signed
remainder suffices to transfer a near bound. We spend one third of
the admissible error on each of the prime, log and centre terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsSlack

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsNodes (nearPower)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderPos remainderNeg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (k D P N H Q R : PTm n) :=
  le (k*(D*Q+H*N)) (k*(D*R+H*P)+D*H)

ipra_subst signed

theorem positive_part (k D P N H Q R : PTm n)
    (h : Γ ⊢[PRAAx] signed k D P N H Q R) :
    Γ ⊢[PRAAx] le (k*(D*monus Q R)) (H*(k*monus P N+D)) := by
  unfold signed at h
  have upperP := mul_le_mul_left (k*H) (Common.le_add_monus (Γ := Γ) P N)
  ipra_rcases le_total R Q as more | less with *
  · have exactQ := congrMul (.eqRefl (k*D)) (eq_add_of_le more)
    ipra_le! with [h,exactQ,upperP]
  · ipra_rw [show _ ⊢[PRAAx] monus Q R ≐ zero from less]
    ipra_le!

theorem components (k φ L F G X Y A B u v w z : PTm n)
    (prime : Γ ⊢[PRAAx] le (num 3*k*(F*Y)) (num 3*k*(G*X)+F*G*L))
    (log : Γ ⊢[PRAAx] le (num 3*k*(G*A)) (num 3*k*(F*B)+F*G*φ))
    (center : Γ ⊢[PRAAx] le (num 3*k*(F*w+G*v)) (num 3*k*(G*u+F*z)+F*G)) :
    Γ ⊢[PRAAx] signed k (φ*L*F) (φ*(X+L*u)) (L*(A+φ*v))
      (φ*L*G) (φ*(Y+L*w)) (L*(B+φ*z)) := by
  unfold signed
  apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 3) by ipra_pos)
  ipra_le! with [mul_le_mul_left (φ*φ*L) prime,mul_le_mul_left (φ*L*L) log,
    mul_le_mul_left (φ*φ*L*L) center]

theorem near (s g : SmoothingData) (k t y u v w z : PTm n)
    (large : Γ ⊢[PRAAx] le (pw two (two*(two*t))) k)
    (pos : Γ ⊢[PRAAx] le one (remainderDen s y))
    (close : Γ ⊢[PRAAx] signed k (remainderDen s y) (remainderPos s y u) (remainderNeg s y v)
      (remainderDen g y) (remainderPos g y w) (remainderNeg g y z))
    (source : Γ ⊢[PRAAx] nearPower s k (two*t) y u v) :
    Γ ⊢[PRAAx] nearPower g k t y w z :=
  transfer k t _ _ _ _ large pos (positive_part _ _ _ _ _ _ _ close) source

#print axioms components
#print axioms near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsSlack
