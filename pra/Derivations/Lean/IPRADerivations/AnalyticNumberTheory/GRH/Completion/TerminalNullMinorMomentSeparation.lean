import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentKernel
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! Exact separation with the precision chosen from a single nonzero
coefficient. No uniform bound on all the other entries is needed. -/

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

theorem visible_self (p y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem y (pw p (succ (succ y))) ≐ y := by
  have ht := Valuation.lt_pw hp.andE₁ (succ (succ y))
  exact LeanProofs.IPRA.Foundations.FiniteSetExponential.rem_of_lt
    (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) _))
    (lt_of_le_of_lt (le_trans (le_succ_self _) (le_succ_self _)) ht)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem separate (g : Generated M x) (R V G C m k u X i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (blocks : Blend.blocks a V G C (theory M x))
    (hi : lt i (codeCount a) ∈ theory M x) (live : (entry X i ≐ zero) ∉ theory M x) :
    let T := MinorSource.records a.records R V G C m a.Q k
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      nonzero (weighted a T (entry X i) k l (pw a.p u) X) ∈ theory M x := by
  have survives : (rem (entry X i) (pw a.p (succ (succ (entry X i)))) ≐ zero) ∉ theory M x := by
    intro bad
    have ctx := prepend hp (prepend bad (by simp [Uses] : Uses (theory M x) []))
    exact live (close (maximal M x) ctx
      ((visible_self a.p (entry X i) (item ctx 0)).eqSymm.eqTrans (item ctx 1)))
  obtain ⟨l,hl,hit,_⟩ := record_detection a g R V G C m (entry X i) k u X i hp hk ok blocks hi survives
  exact ⟨l,hl,hit⟩

#print axioms visible_self
#print axioms separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
