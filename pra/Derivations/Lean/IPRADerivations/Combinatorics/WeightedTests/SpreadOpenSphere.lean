import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenPowers
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenClockBound

/-! # Cancellation of the open-cell sphere factors

Write p/q for the π sample and P/Q for the lower root clock in
units of twice that sample. The product of sphere densities in the
unitary volume ratio leaves the exponent depth + 2ρ + 1 on π.
The inverse squared covolume pays depth of those powers. Reserve a
factor of two at each place in the denominator of the cell bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadBesselFactorials (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b k f ρ p q P Q R : PTm n}

def depth (k ρ : PTm n) := ρ*(two*k+two*ρ+one)

def cellNum (q k ρ : PTm n) := series k (two*ρ+one)*pw q (depth k ρ+(two*ρ+one))
def cellDen (p k ρ : PTm n) :=
  pw two (two*ρ+one)*pw p (depth k ρ+(two*ρ+one))*fact (pred k)

def rootNum (q Q k f ρ : PTm n) := pw (pw (q*Q) (depth k ρ)) f
def rootDen (p P k f ρ : PTm n) := pw (pw two ρ*pw (p*P) (depth k ρ)) f

ipra_subst depth
ipra_subst cellNum [SpreadBesselFactorials.subst_series,subst_depth]
ipra_subst cellDen [subst_depth,fact]
ipra_subst rootNum [subst_depth]
ipra_subst rootDen [subst_depth]

theorem sphere_bound (f ρ : PTm n)
    (hk : Γ ⊢[PRAAx] le one k)
    (hp : Γ ⊢[PRAAx] le p (num 4*q)) (hP : Γ ⊢[PRAAx] le P (R*Q))
    (hb : Γ ⊢[PRAAx] le (pw (num 8*k*R) (num 4)) b) :
    Γ ⊢[PRAAx] le (pw (pw (cellDen p k ρ) f*denProd P Q b k f ρ*rootNum q Q k f ρ) (num 4))
      (pw b (k*f)*pw (pw (cellNum q k ρ) f*numProd P Q b k f ρ*rootDen p P k f ρ) (num 4)) := by
  have small := open_clock_bound ρ hk hp hP hb
  let common := series k (two*ρ+one)*pw two ρ*pw (p*P) (depth k ρ)*pw (q*Q) (depth k ρ)
  have paid := pw_le_pw f (mul_le_mul_left (pw common (num 4)) small)
  ipra_rw [numProd_eq,denProd_eq]
  unfold cellNum cellDen rootNum rootDen depth
  unfold common depth at paid
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) paid

#print axioms sphere_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
