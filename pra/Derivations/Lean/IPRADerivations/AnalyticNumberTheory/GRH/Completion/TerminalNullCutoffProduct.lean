import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialTruncation

/-! Convolve the retained series W with the selected list of powers
of couplings. The variable m counts exponential factors, whereas the
degree bound of the product uses the sum of all power exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open TerminalJetExponential (starts subst_starts starts_zero product_starts power_starts
  orderBit subst_orderBit order_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def couplingCap (p N J m : PTm n) := N + repeatedCount p J m*N
ipra_subst couplingCap

private def couplingStep : PTm 3 :=
  let x := sndT (var 2)
  let p := fstT (fstT x)
  let N := sndT (fstT x)
  let A := fstT (sndT x)
  let J := sndT (sndT x)
  let b := pw p (entry J (var 0))
  product (var 1) (power (entry A (var 0)) N b) (couplingCap p N J (var 0)) (b*N)

def couplingProduct (p N W A J m : PTm n) :=
  ap2 (rec2 (fstT (var 0)) couplingStep) m (pairT W (pairT (pairT p N) (pairT A J)))
ipra_subst couplingProduct

theorem coupling_cap_succ (p N J m : PTm n) :
    Γ ⊢[PRAAx] couplingCap p N J (succ m) ≐ couplingCap p N J m + pw p (entry J m)*N := by
  have h : Γ ⊢[PRAAx] repeatedCount p J (succ m) ≐ repeatedCount p J m + pw p (entry J m) :=
    (sum_succ _ _ _).eqTrans (congrAdd (.eqRefl _) (repeated_body_at _ _ _))
  unfold couplingCap
  ipra_lc 𝔞 N*natEq h

theorem coupling_product_zero (p N W A J : PTm n) :
    Γ ⊢[PRAAx] couplingProduct p N W A J zero ≐ W := by
  refine (rec2_zero (fstT (var 0)) couplingStep _).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem coupling_product_succ (p N W A J m : PTm n) :
    let b := pw p (entry J m)
    Γ ⊢[PRAAx] couplingProduct p N W A J (succ m) ≐ product (couplingProduct p N W A J m)
      (power (entry A m) N b) (couplingCap p N J m) (b*N) := by
  intro b
  refine (rec2_succ (fstT (var 0)) couplingStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 couplingStep m (couplingProduct p N W A J m)
    (pairT W (pairT (pairT p N) (pairT A J))) ≐ _
  ipra_eval [couplingStep,subst_product,subst_power,subst_entry,subst_couplingCap]

#print axioms coupling_cap_succ
#print axioms coupling_product_zero
#print axioms coupling_product_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
