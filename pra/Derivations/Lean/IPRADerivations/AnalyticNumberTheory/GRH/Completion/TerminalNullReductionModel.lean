import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionTerm

/-! Use pointwise checks in a generated model for the Gaussian sum and product congruence laws. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (g : Generated M x) (A B : PTm 2) (p k N y z : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      qAgrees p k (inst2 A i y) (inst2 B i z) ∈ theory M x)

include g h

theorem terms_in_model :
    Fm.all (lt (var 0) (Syn.shift N) ⟶
      qAgrees (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift y))
        (inst2 B (var 0) (Syn.shift z))) ∈ theory M x := by
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_qAgrees,subst_inst2,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  exact h

include hp

theorem sum_in_model :
    qAgrees p k (GaussianRationalFiniteSum.sum A N y) (GaussianRationalFiniteSum.sum B N z)
      ∈ theory M x := by
  have ctx := prepend hp (prepend (terms_in_model g A B p k N y z h)
    (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (q_agree_sum _ _ _ _ _ _ _ (item ctx 0) (item ctx 1))

theorem product_in_model
    (ha : ∀ i : PTm 1, lt i N ∈ theory M x → qIntegral p (inst2 A i y) ∈ theory M x) :
    qAgrees p k (GaussianRationalFiniteProduct.qprod A N y)
      (GaussianRationalFiniteProduct.qprod B N z) ∈ theory M x := by
  have int : Fm.all (lt (var 0) (Syn.shift N) ⟶
      qIntegral (Syn.shift p) (inst2 A (var 0) (Syn.shift y))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_qIntegral,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact ha
  have ctx := prepend hp (prepend int (prepend (terms_in_model g A B p k N y z h)
    (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (q_agree_product _ _ _ _ _ _ _ (item ctx 0)
    (item ctx 1) (item ctx 2))

#print axioms terms_in_model
#print axioms sum_in_model
#print axioms product_in_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
