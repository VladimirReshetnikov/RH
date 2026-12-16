import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurPrice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurLocal

/-! # Price a minor-dominated term from two separate mass estimates

The original cut index is the product of the two row indices.
The count scale is P/N^(k f), and the identity moment is P d. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (massBound minor_price)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {m b P v d U V I J a : PTm n}

theorem minor_charge (r : PairRow n) (x : Cut n) (s : SchurSum n) (P : PTm n)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N a r.f)
    (hj : Γ ⊢[PRAAx] le one x.rank)
    (even : Γ ⊢[PRAAx] r.k ≐ two*quo r.k two)
    (small : Γ ⊢[PRAAx] le x.term (pw r.N r.f*x.minor))
    (index : Γ ⊢[PRAAx] x.index ≐ I*J)
    (dim : Γ ⊢[PRAAx] le d (pw b (two*(r.k*r.f))))
    (low : Γ ⊢[PRAAx] le v (pw b (num 4*(r.k*r.f))))
    (scale : Γ ⊢[PRAAx] le (U*V*(s.R*m)) (pw b (num 3*(r.k*r.f))*s.D))
    (direct : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d U I s.forward)
    (inverse : Γ ⊢[PRAAx] massBound r.M b x.rank r.k r.f x.minor d V J s.reverse) :
    Γ ⊢[PRAAx] r.charge x s m s.forward s.reverse P v (pw b (r.k*r.f))
      (pw r.N (r.k*r.f)*(P*d)) := by
  have hb := le_trans Common.one_le_two par.andE₁
  have level := le_trans (pw_le_pw_exp hb (by ipra_le! : Γ ⊢[PRAAx] le (num 17) (num 19)))
    par.andE₂.andE₂.andE₂.andE₁
  have paid := minor_price r.N P hb hj level dim low scale even direct inverse
  ipra_rw [← index] at paid
  refine .andI (le_refl _) (.andI (le_refl _) (.andI ?_ (.impI paid.wk)))
  ipra_enter [large] with [small]
  exact le_lt_absurd _ small large

#print axioms minor_charge

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
