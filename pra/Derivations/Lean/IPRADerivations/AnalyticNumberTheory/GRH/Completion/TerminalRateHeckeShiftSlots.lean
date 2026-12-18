import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeShiftSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTorsion

/-! # Local Hecke tests with a shared auxiliary root of unity -/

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
open SignedPrimeHeight.CyclicProgram (shiftTests torsion_tests_of_shifts)

variable {Δ : List (Fm PTm 2)} (b : LocalField) (D n : PTm 1)
  (f x T k i W h j : PTm 2) {q p : PTm 1} {G V A t : PTm 2}

def shiftedTests (A t : PTm 2) (q p : PTm 1) :=
  let m := b.size D
  let F := b.F D
  shiftTests f x b.degree F T k i W h j q p D n ⋏
  shapes f m (Syn.shift n) x ⋏ liveFactors f m (Syn.shift n) x ⋏
  lattice (var 0) F (comparison f F A m (Syn.shift n) x t) m

theorem tests_of_shifts (hp : Δ ⊢[PRAAx] prime (var 0))
    (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) (field : Δ ⊢[PRAAx] b.reads D G V)
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hr : Δ ⊢[PRAAx] le two (Syn.shift p))
    (test : Δ ⊢[PRAAx] shiftedTests b D n f x T k i W h j A t q p) :
    Δ ⊢[PRAAx] (fromTorsion b D n f x T k i q p).tests b D A t q p := by
  have size := Common.one_le_mul _ _ field.andE₁ hd
  have roots := torsion_tests_of_shifts hp size (sequence_length _ _ _)
    (RationalScalarRows.shaped _ _) field.andE₂.andE₁ test.andE₂.andE₁ test.andE₂.andE₂.andE₁ test.andE₁
  exact tests_of_roots b D n f x T k i hp hd field hq hr (.andI roots test.andE₂)

#print axioms tests_of_shifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicSlots
