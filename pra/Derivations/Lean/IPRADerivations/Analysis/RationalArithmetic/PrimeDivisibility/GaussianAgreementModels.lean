import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianAgreementSums
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Gaussian congruence for sums and products at an arbitrary model point.
Bounded search detects a failed term congruence or integrality test at a named index. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)

variable {M : PRAModel} {x : M.V} (A B : PTm 2) (p k N y z : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      qAgrees p k (inst2 A i y) (inst2 B i z) ∈ theory M x)

include h

theorem terms_in_model :
    Fm.all (lt (var 0) (Syn.shift N) ⟶
      qAgrees (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift y))
        (inst2 B (var 0) (Syn.shift z))) ∈ theory M x := by
  refine bounded M x _ (qAgrees_QF _ _ _ _) N ?_
  simpa only [subst_qAgrees, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h

include hp

theorem sum_in_model :
    qAgrees p k (GaussianRationalFiniteSum.sum A N y) (GaussianRationalFiniteSum.sum B N z)
      ∈ theory M x :=
  of_derivation (ipra_uses [hp, terms_in_model A B p k N y z h])
    (q_agree_sum A B p k N y z Prf.hyp0 Prf.hyp1)

theorem product_in_model
    (ha : ∀ i : PTm 1, lt i N ∈ theory M x → qIntegral p (inst2 A i y) ∈ theory M x) :
    qAgrees p k (GaussianRationalFiniteProduct.qprod A N y)
      (GaussianRationalFiniteProduct.qprod B N z) ∈ theory M x := by
  have int : Fm.all (lt (var 0) (Syn.shift N) ⟶
      qIntegral (Syn.shift p) (inst2 A (var 0) (Syn.shift y))) ∈ theory M x := by
    refine bounded M x _ (qIntegral_QF _ _) N ?_
    simpa only [subst_qIntegral, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using ha
  exact of_derivation (ipra_uses [hp, int, terms_in_model A B p k N y z h])
    (q_agree_product A B p k N y z Prf.hyp0 Prf.hyp1 Prf.hyp2)

#print axioms terms_in_model
#print axioms sum_in_model
#print axioms product_in_model

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
