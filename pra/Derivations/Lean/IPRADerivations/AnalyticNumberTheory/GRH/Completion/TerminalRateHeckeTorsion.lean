import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTorsionSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCyclic

/-! # Use local roots of unity for the cyclic level tests -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicSlots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicLattice (lattice)
open RationalMonicFamilyProduct (arg norms comparison shapes liveFactors)
open SignedPrimeHeight.CyclicProgram (torsionOperator torsionTests tests_of_torsion)

variable {Δ : List (Fm PTm 2)} (b : LocalField) (D n : PTm 1)
  (f x T k i : PTm 2) {q p : PTm 1} {G V A t : PTm 2}

/-- T supplies flat lists of local torsion coefficients. -/
def fromTorsion (q p : PTm 1) : CyclicSlots :=
  ⟨n,f,x,torsionOperator (b.F D) (b.size D) T (Syn.shift q) (Syn.shift p),k,i⟩

def rootTests (A t : PTm 2) (q p : PTm 1) :=
  let m := b.size D
  let F := b.F D
  torsionTests (norms f) (arg F m x) b.degree F T k i q p D n ⋏
  shapes f m (Syn.shift n) x ⋏ liveFactors f m (Syn.shift n) x ⋏
  lattice (var 0) F (comparison f F A m (Syn.shift n) x t) m

theorem tests_of_roots (hp : Δ ⊢[PRAAx] prime (var 0))
    (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) (field : Δ ⊢[PRAAx] b.reads D G V)
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hr : Δ ⊢[PRAAx] le two (Syn.shift p))
    (h : Δ ⊢[PRAAx] rootTests b D n f x T k i A t q p) :
    Δ ⊢[PRAAx] (fromTorsion b D n f x T k i q p).tests b D A t q p := by
  have size := Common.one_le_mul _ _ field.andE₁ hd
  exact .andI (tests_of_torsion hp size (sequence_length _ _ _)
    (RationalScalarRows.shaped _ _) field.andE₂.andE₁ hq hr h.andE₁) h.andE₂

#print axioms tests_of_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicSlots
