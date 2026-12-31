import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumOrdinary
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootBranches

/-! # The two quadratic branches at ordinary conductor primes

The conductor and 2310 have the same prime divisors. At each such
prime the lifted root has residue zero and its conjugate has residue
one. Away from the conductor no root of X² − X + 2310 vanishes.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumOrdinary

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open FactorVector (prime_dvd_pw)
open Primes (prime)
open QuadraticRootLift (root root_zero_iff complement_one)
open SpreadNeighborOrdinaryConductor (conductor odd)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_dvd_conductor (a b : PTm n) :
    Γ ⊢[PRAAx] dvd (num 2310) (conductor a b) := by
  unfold conductor odd
  refine dvd_of_multiple (k := pw (num 2) a * pw (num 3) b) ?_
  refine (congrMul (pw_succ _ _) (congrMul (pw_succ _ _) (.eqRefl _))).eqTrans ?_
  ipra_ring

theorem prime_conductor (a b p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (dvd p (num 2310)) (dvd p (conductor a b)) :=
  .iffI (.impI (dvd_trans_all Prf.hyp0 (parameter_dvd_conductor a b)))
    (.impI (prime_dvd_pw hp.wk (dvd_trans_all Prf.hyp0 (conductor_dvd a b))))

theorem zero_root_iff (a b p K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let r := root (num 2310) (val p K)
    Γ ⊢[PRAAx] Fm.iff (dvd p (conductor a b)) ((rem (r*r+num 2310) p ≐ rem r p) ⋏ dvd p r) :=
  (prime_conductor a b p hp).iffSymm.iffTrans (root_zero_iff _ _ _)

theorem root_branches (a b p K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd p (conductor a b)) :
    let r := root (num 2310) (val p K)
    Γ ⊢[PRAAx] dvd p r ⋏ (remainder (ZT.ofNat one - ZT.ofNat r) p ≐ one) := by
  have d := ((zero_root_iff a b p K hp).iffMp hd).andE₂
  exact .andI d (complement_one hp.andE₁ d)

#print axioms parameter_dvd_conductor
#print axioms prime_conductor
#print axioms zero_root_iff
#print axioms root_branches

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumOrdinary
