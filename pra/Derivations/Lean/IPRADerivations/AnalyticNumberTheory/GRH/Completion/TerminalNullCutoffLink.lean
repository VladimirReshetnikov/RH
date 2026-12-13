import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainSupport

/-! An individual pair of substituted variables contributes X^(p^e)Y
to the coupling. The coefficients through order p^e vanish whenever
both variables have zero constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts starts_one coefficient_vanishes power_starts)
open TerminalJetChain (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linkCoefficient (p e N X Y k : PTm n) :=
  coefficient (power X N (pw p e)) Y N (succ (pw p e*N)) k
ipra_subst linkCoefficient

theorem link_zero (p e N X Y k : PTm n)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ scalarZero) (hy : Γ ⊢[PRAAx] entry Y zero ≐ scalarZero)
    (hk : Γ ⊢[PRAAx] lt k (pw p e + one)) :
    Γ ⊢[PRAAx] linkCoefficient p e N X Y k ≐ scalarZero :=
  coefficient_vanishes _ _ _ N _ _ k (power_starts X N one (pw p e) (starts_one _ _ hx))
    (starts_one _ _ hy) (lt_congr (.eqRefl _) (congrAdd (Common.mul_one_right _).eqSymm (.eqRefl _)) hk)

def linkData (p e N X Y : PTm n) := pairT (pairT p e) (pairT N (pairT X Y))
ipra_subst linkData

def linkBody : PTm 2 :=
  let x := fstT (var 1)
  let i := var 0
  let y := sndT (sndT x)
  linkCoefficient (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x))
    (entry (fstT y) i) (entry (sndT y) i) (sndT (var 1))

theorem link_body_at (p e N X Y i k : PTm n) :
    Γ ⊢[PRAAx] inst2 linkBody i (pairT (linkData p e N X Y) k) ≐
      linkCoefficient p e N (entry X i) (entry Y i) k := by
  ipra_eval [linkData,linkBody,subst_linkCoefficient,subst_entry]

#print axioms link_zero
#print axioms link_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
