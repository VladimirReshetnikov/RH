import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurMinor

/-! # Local size at the low moment

Use the coordinate count and the original level assumptions. When
the term discriminant vanishes only the leading minor is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (massBound)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {m b P d U V I J a Y H L Q Z : PTm n}

open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

theorem low_size (r : PairRow n) (x : Cut n) (s : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (rep : Γ ⊢[PRAAx] s.represents H m L Q Z)
    (hp : Γ ⊢[PRAAx] le one P) (hn : Γ ⊢[PRAAx] le one r.N)
    (hx : Γ ⊢[PRAAx] le one x.minor)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N a r.f)
    (hj : Γ ⊢[PRAAx] le one x.rank)
    (even : Γ ⊢[PRAAx] r.k ≐ two*quo r.k two)
    (zeroTerm : Γ ⊢[PRAAx] x.term ≐ zero)
    (index : Γ ⊢[PRAAx] x.index ≐ I*J)
    (size : Γ ⊢[PRAAx] le r.k b) (room : Γ ⊢[PRAAx] le (one+Y) b)
    (coord : Γ ⊢[PRAAx] le d (pw (r.k+Y*b) (r.k*r.f)))
    (scale : Γ ⊢[PRAAx] le (U*V*(s.R*m)) (pw b (num 3*(r.k*r.f))*s.D))
    (direct : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d U I s.forward)
    (inverse : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d V J s.reverse) :
    Γ ⊢[PRAAx] r.localSize x H Z m P (pw (pw b (r.k*r.f)) (num 4)) (pw b (r.k*r.f))
      (pw r.N (r.k*r.f)*(P*d)) := by
  have hb := le_trans Common.one_le_two par.andE₁
  have hm := le_trans (pw_one_le hb _) par.andE₂.andE₂.andE₂.andE₁
  have dim : Γ ⊢[PRAAx] le d (pw b (two*(r.k*r.f))) := by
    have bound : Γ ⊢[PRAAx] le (r.k+Y*b) (pw b two) :=
      le_trans (Common.add_le_add size (le_refl _))
        (le_congr (by ipra_ring) (Common.pw_two b).eqSymm (mul_le_mul_right b room))
    exact le_trans coord (le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw (r.k*r.f) bound))
  have small := le_congr zeroTerm.eqSymm (.eqRefl (pw r.N r.f*x.minor)) (zero_le _)
  exact r.schur_local x s sh ph left right hp hm hn hx (pw_one_le (pw_one_le hb _) _) rep
    (r.minor_charge x s P par hj even small index dim
      (le_congr (by ipra_pow_eq) (.eqRefl _) (le_refl _)) scale direct inverse)

#print axioms low_size

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
