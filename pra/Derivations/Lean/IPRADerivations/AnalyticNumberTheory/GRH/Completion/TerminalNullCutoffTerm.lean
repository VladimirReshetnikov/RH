import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected

/-! The term with coefficient λ_i in the finite coupling sum is
λ_i times the p^j power of its selected coupling. Coefficients below
the computed order vanish even if the weight is not a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply)
open RationalPolynomialPowers (power subst_power)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts padded_zero multiply_zero_right)
open TerminalJetChain (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def xiTerm (p N A J B i k : PTm n) :=
  let b := pw p (entry J i)
  multiply (entry B i) (RationalPolynomialBuffersGaussianEmbedding.padded
    (power (entry A i) N b) (succ (b*N)) k)
ipra_subst xiTerm [RationalPolynomialBuffersGaussianEmbedding.subst_padded]

def xiData (p N A J B : PTm n) := pairT (pairT p N) (pairT A (pairT J B))
ipra_subst xiData

def xiBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT x
  xiTerm (fstT (fstT x)) (sndT (fstT x)) (fstT y) (fstT (sndT y)) (sndT (sndT y))
    (var 0) (sndT (var 1))

theorem xi_body_at (p N A J B i k : PTm n) :
    Γ ⊢[PRAAx] inst2 xiBody i (pairT (xiData p N A J B) k) ≐ xiTerm p N A J B i k := by
  ipra_eval [xiBody,xiData,subst_xiTerm]

theorem xi_term_zero (p N A J B E m i k : PTm n)
    (ha : Γ ⊢[PRAAx] couplingInputs p N A E m) (hi : Γ ⊢[PRAAx] lt i m)
    (hk : Γ ⊢[PRAAx] lt k (couplingDegree p (entry E i) (entry J i))) :
    Γ ⊢[PRAAx] xiTerm p N A J B i k ≐ scalarZero := by
  have h : Γ ⊢[PRAAx] starts (entry A i) (succ N) (pw p (entry E i) + one) := by
    ipra_elim ha at i with [hi] using [couplingInputs,subst_starts,subst_entry]
  have z := padded_zero _ _ _ _ (coupling_power_starts _ _ _ _ _ h) hk
  exact (RationalAlgebra.multiply_congr (.eqRefl (entry B i)) z).eqTrans (multiply_zero_right _)

theorem xi_term_support (p d N A J B E m i k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] le k d)
    (nz : Γ ⊢[PRAAx] neg (xiTerm p N A J B i k ≐ scalarZero)) :
    Γ ⊢[PRAAx] lt (entry E i + entry J i) (slotDigits p d) := by
  ipra_cases (lt_or_le k (couplingDegree p (entry E i) (entry J i))) as [bad,ok]
    with [hp,ha,hi,hk,nz]
  · exact .botE _ (nz.impE (xi_term_zero _ _ _ _ _ _ _ _ _ ha hi bad))
  exact coupling_degree_lt _ _ _ _ hp (le_trans ok hk)

#print axioms xi_body_at
#print axioms xi_term_zero
#print axioms xi_term_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
