import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ProjectedIntegerTrace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTrace
import IPRADerivations.Combinatorics.NewtonBernoulliValues

/-! # Constant coefficients of three projected Newton polynomials

Use the same normalization of the Ramanujan projector in all three
degrees. Each factor of N from the unnormalized trace cancels the
denominator of the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (cyclicTensor rationalProduct)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (integerCode)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta beta_two beta_four beta_six)
open JordanTotient (jordan)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def constant (k : ℕ) (N : PTm n) :=
  entry (rationalProduct (cyclicTensor N) N (integers (betaBody k) N) (rationalProjector N)) zero

theorem constant_of_value (e : ℕ) (c : ZT n) (hn : Γ ⊢[PRAAx] le one N)
    (hv : Γ ⊢[PRAAx] ZT.eq (beta N (num (e+1)) zero) (c * ZT.ofNat (pw N (num (e+1))))) :
    Γ ⊢[PRAAx] constant (e+1) N ≐ integerCode (c * ZT.ofNat (jordan (e+1) N)) :=
  projected_constant (betaBody (e+1)) hn (trace_of_value e hn hv)

theorem constant_two (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] constant 2 N ≐ integerCode (ZT.ofNat (jordan 2 N)) := by
  apply projected_constant (betaBody 2) hn
  have hv : Γ ⊢[PRAAx] ZT.eq (beta N (num 2) zero) (ZT.ofNat one * ZT.ofNat (pw N (num 2))) := by
    change Γ ⊢[PRAAx] ZT.eq (beta N two zero) (ZT.ofNat one * ZT.ofNat (pw N two))
    ipra_zlc beta_two (Γ := Γ) N
  change Γ ⊢[PRAAx] ZT.eq (traceSum 1 N) (ZT.ofNat N * ZT.ofNat (jordan 2 N))
  ipra_zlc trace_of_value 1 hn hv

theorem constant_four (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] constant 4 N ≐ integerCode (-ZT.ofNat (num 4) * ZT.ofNat (jordan 4 N)) := by
  apply constant_of_value 3 _ hn
  ipra_zlc beta_four (Γ := Γ) N

theorem constant_six (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] constant 6 N ≐ integerCode (ZT.ofNat (num 120) * ZT.ofNat (jordan 6 N)) := by
  apply constant_of_value 5 _ hn
  ipra_zlc beta_six (Γ := Γ) N

#print axioms constant_of_value
#print axioms constant_two
#print axioms constant_four
#print axioms constant_six

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns
