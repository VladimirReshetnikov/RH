import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeQuotientSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTorsion

/-! # Polynomial divisibility tests for the two local families -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicSlots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicLattice (lattice)
open RationalMonicFamilyProduct (comparison shapes liveFactors)
open SignedPrimeHeight.CyclicProgram (quotientTests torsion_tests_of_quotients)

variable {Δ : List (Fm PTm 2)} (b : LocalField) (D n : PTm 1)
  (f x T k i : PTm 2) {q p : PTm 1} {G V A t : PTm 2}

def polynomialTests (A t : PTm 2) (q p : PTm 1) :=
  let m := b.size D
  let F := b.F D
  quotientTests f x b.degree F T k i q p D n ⋏
  shapes f m (Syn.shift n) x ⋏ liveFactors f m (Syn.shift n) x ⋏
  lattice (var 0) F (comparison f F A m (Syn.shift n) x t) m

theorem tests_of_quotients (hp : Δ ⊢[PRAAx] prime (var 0))
    (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) (field : Δ ⊢[PRAAx] b.reads D G V)
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hr : Δ ⊢[PRAAx] le two (Syn.shift p))
    (h : Δ ⊢[PRAAx] polynomialTests b D n f x T k i A t q p) :
    Δ ⊢[PRAAx] (fromTorsion b D n f x T k i q p).tests b D A t q p := by
  have size := Common.one_le_mul _ _ field.andE₁ hd
  have roots := torsion_tests_of_quotients hp size (sequence_length _ _ _)
    (RationalScalarRows.shaped _ _) field.andE₂.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₁
  exact tests_of_roots b D n f x T k i hp hd field hq hr (.andI roots h.andE₂)

#print axioms tests_of_quotients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicSlots
