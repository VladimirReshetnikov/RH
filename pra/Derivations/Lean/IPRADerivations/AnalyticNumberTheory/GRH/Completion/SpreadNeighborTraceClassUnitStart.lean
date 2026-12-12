import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitSupport

/-! Initialize the coprime product and verify the precise gcd
condition when the sieve appends a maximal prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open FactorVector (R R_pos R_succ not_dvd_R)
open EulerProduct (eB)
open Valuation (prime_of_isP)
open SourceCoefficientReductionSignedScalar (signed_one)

theorem total_one (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] total one q k ≐ GaussianRationalSyntheticDivision.qone := by
  have h := ConvolutionSigned.convolution_at_one (Γ := Γ) muBody countBody (pairT (succ q) k)
  rw [mu_read,count_read] at h
  have u := unit_mu hq
  have y : Γ ⊢[PRAAx] amount one k ≐ one := by
    unfold amount
    exact (congrMul (.eqRefl _) (eqb_of_eq (Euler.rem_one _))).eqTrans (one_mul _)
  refine (coded_eq h).eqTrans (Prf.eqTrans ?_ signed_one)
  refine (signed_mul _ _ _ _).eqSymm.eqTrans ?_
  dsimp only [ZT.ofNat]
  ipra_rw [fst_pair,snd_pair,u.andE₁,u.andE₂,y] using [Mobius.muP,Mobius.muN,Mobius.sq,Mobius.om,
    subst_amount,subst_signed,GaussianRationalHorner.subst_qmul]
  exact (SpreadNeighborDeterminantScaling.natural_mul _ _).eqTrans
    (signed_congr_parts (one_mul _) (.eqRefl _))

theorem append_power (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] R (succ p) q ≐ R p q * pw p (succ (pred (val p q))) :=
  (R_succ _ _).eqTrans (congrMul (.eqRefl _) ((take_power hq h).eqTrans (pw_succ _ _).eqSymm))

theorem coprime_prefix (q e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gcd (R p q) (pw p e) ≐ one := by
  have v := R_pos (Γ := Γ) p q
  exact Totient.coprime_pow v (gcd_comm_one v
    (LeanProofs.IPRA.gcd_prime hp (not_dvd_R q hp (le_refl _)))) e

#print axioms total_one
#print axioms coprime_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
