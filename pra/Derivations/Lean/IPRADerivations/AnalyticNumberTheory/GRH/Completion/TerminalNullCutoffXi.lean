import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSeries

/-! Form the finite weighted sum of powers of couplings. Its order is
at least two, even if some coupling has exponent edge zero. -/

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

def xiRow : PTm 2 :=
  RationalFiniteSum.sum xiBody (fstT (var 1)) (pairT (sndT (var 1)) (var 0))

def xiTable (p N A J B m : PTm n) :=
  sequence xiRow (succ N) (pairT m (xiData p N A J B))
ipra_subst xiTable

theorem xi_at (p N A J B m k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ N)) :
    Γ ⊢[PRAAx] entry (xiTable p N A J B m) k ≐
      RationalFiniteSum.sum xiBody m (pairT (xiData p N A J B) k) := by
  refine (sequence_decode xiRow hk).eqTrans ?_
  ipra_eval [xiRow,RationalFiniteSum.subst_sum]

theorem coupling_degree_two (p e j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le two (couplingDegree p e j) := by
  have t := pw_one_le (le_trans Common.one_le_two hp.andE₁) j
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ t t)) (coupling_degree_double p e j hp)

theorem xi_starts (p N A J B E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m) :
    Γ ⊢[PRAAx] starts (xiTable p N A J B m) (succ N) two := by
  unfold starts
  ipra_enter [hk,low] with [hp,ha] using [Fermat.subst_prime,subst_couplingInputs,subst_xiTable,two,subst_scalarZero]
  refine (xi_at _ _ _ _ _ _ _ hk).eqTrans (sum_of_zero _ _ _ ?_)
  ipra_enter [hi] with [hp,ha,low] using [Fermat.subst_prime,subst_couplingInputs,subst_xiData,two,subst_scalarZero]
  exact (xi_body_at _ _ _ _ _ _ _).eqTrans (xi_term_zero _ _ _ _ _ _ _ _ _ ha hi
    (lt_of_lt_of_le low (coupling_degree_two _ _ _ hp)))

#print axioms xi_at
#print axioms coupling_degree_two
#print axioms xi_starts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
