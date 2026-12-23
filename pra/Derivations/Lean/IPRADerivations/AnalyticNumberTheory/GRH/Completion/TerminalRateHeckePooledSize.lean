import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalarSize

/-! # Cost of pooling the local errors

The ramified ratios contribute a multiple of the valuation of one
fixed factor of at most x^34 bits. The dyadic error occurs in both
the ratios and the projections. Their combined weighted cost fits
in v x^59 units per lift, even with the rank bound k ≤ r + 1. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pooledZ (m r v : PTm n) := num 3*v*pairs m r

def pooledA (r f : PTm n) := (num 4*f+num 3)*r

def pooledC (m r k v : PTm n) := pooledZ m r v + m*v*(r+k)*(one+two*(num 5*r))

theorem pooled_size (x m r k f v : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 2673) x)
    (hm : Γ ⊢[PRAAx] le m x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hk : Γ ⊢[PRAAx] le k (succ r))
    (hf : Γ ⊢[PRAAx] le f (pw x (num 12))) :
    Γ ⊢[PRAAx] le (two*pooledZ m r v*pooledA r f*pw x (num 34)+two*pooledC m r k v)
      (v*pw x (num 59)) := by
  have x₁ := le_trans (Common.one_le_succ (num 2672)) hx
  have z : Γ ⊢[PRAAx] le (pooledZ m r v) (num 45*v*pw x (num 7)) := by
    unfold pooledZ pairs
    exact le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left (num 3*v)
      (Common.mul_le_mul (Common.mul_le_mul hm hm) (mul_le_mul_left (num 5) hr)))
  have a : Γ ⊢[PRAAx] le (pooledA r f) (num 21*pw x (num 17)) := by
    have mult : Γ ⊢[PRAAx] le (num 4*f+num 3) (num 7*pw x (num 12)) := by
      ipra_le! with [hf,pw_one_le x₁ (num 12)]
    unfold pooledA
    exact le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul mult hr)
  have c : Γ ⊢[PRAAx] le (pooledC m r k v) (num 262*v*pw x (num 11)) := by
    have ranks : Γ ⊢[PRAAx] le (r+k) (num 7*pw x (num 5)) := by
      ipra_le! with [hk,hr,pw_one_le x₁ (num 5)]
    have ratios : Γ ⊢[PRAAx] le (one+two*(num 5*r)) (num 31*pw x (num 5)) := by
      ipra_le! with [hr,pw_one_le x₁ (num 5)]
    have q : Γ ⊢[PRAAx] le (m*v*(r+k)*(one+two*(num 5*r))) (num 217*v*pw x (num 11)) :=
      le_congr (.eqRefl _) (by ipra_pow_eq)
        (Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_right v hm) ranks) ratios)
    have z' := le_trans z (mul_le_mul_left (num 45*v)
      (pw_le_pw_exp x₁ (by ipra_le! : Γ ⊢[PRAAx] le (num 7) (num 11))))
    unfold pooledC
    exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ z' q)
  have u : Γ ⊢[PRAAx] le (two*pooledZ m r v*pooledA r f*pw x (num 34))
      (num 1890*v*pw x (num 58)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq)
      (mul_le_mul_right (pw x (num 34)) (Common.mul_le_mul (mul_le_mul_left two z) a))
  have c' := le_trans c (mul_le_mul_left (num 262*v)
    (pw_le_pw_exp x₁ (by ipra_le! : Γ ⊢[PRAAx] le (num 11) (num 58))))
  have small : Γ ⊢[PRAAx] le (num 2414) x := le_trans (by ipra_le!) hx
  refine le_trans (add_le_add₂ u (mul_le_mul_left two c')) ?_
  exact le_congr (by ipra_ring) (by ipra_pow_eq)
    (mul_le_mul_right (v*pw x (num 58)) small)

#print axioms pooled_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
