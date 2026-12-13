import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentFamily

/-! All vectors annihilated by every record test have zero residue
at every packed exponent, without a separate assumption on the mass. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem record_detection (g : Generated M x) (R V G C m P k u X i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (blocks : Blend.blocks a V G C (theory M x))
    (hi : lt i (codeCount a) ∈ theory M x)
    (live : (rem (entry X i) (pw a.p (succ (succ P))) ≐ zero) ∉ theory M x) :
    let T := MinorSource.records a.records R V G C m a.Q k
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      nonzero (weighted a T P k l (pw a.p u) X) ∈ theory M x ∧
      sDivisible a.p (u + succ (succ P))
        (multiply (Blend.mass a T) (weighted a T P k l (pw a.p u) X)) ∉ theory M x :=
  weighted_detection a g _ P k u X i hp hk ok (Blend.mass_nonzero a g R V G C m k blocks) hi live

theorem record_kernel (g : Generated M x) (R V G C m P k u X : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (blocks : Blend.blocks a V G C (theory M x))
    (dead : ∀ l : PTm 1, lt l a.degree ∈ theory M x →
      nonzero (weighted a (MinorSource.records a.records R V G C m a.Q k) P k l (pw a.p u) X)
        ∉ theory M x) :
    ∀ i : PTm 1, lt i (codeCount a) ∈ theory M x →
      (rem (entry X i) (pw a.p (succ (succ P))) ≐ zero) ∈ theory M x := by
  intro i hi
  by_contra live
  obtain ⟨l,hl,hit,_⟩ := record_detection a g R V G C m P k u X i hp hk ok blocks hi live
  exact dead l hl hit

#print axioms record_detection
#print axioms record_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
