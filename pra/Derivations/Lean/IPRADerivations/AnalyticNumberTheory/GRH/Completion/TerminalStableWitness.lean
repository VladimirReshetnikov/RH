import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableExtension

/-! Quantify over rational bases and their integral transition matrices. A successful pivot supplies both witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeMap (carries subst_carries)
open TerminalLatticeSpan (basis nonsingular commutes subst_commutes monic subst_monic inherit_map extend transfer)
open TerminalLatticeBlocks (satisfiesMonic subst_satisfiesMonic common subst_common of_carries)
open TerminalLatticeJoint (localTrace localLine on_lattice subst_mixed)
open SpreadCodedPAdicIntegrality (subst_qIntegral)
open TerminalLatticeDescent (run settled stable subst_run)
open TerminalLatticeSpan (coords)
open RationalMatrixProductDeterminant (product)
open TerminalLatticeJoint (subst_localTrace)
open TerminalLatticePolynomial (central subst_central)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def invariant (p Y B m : PTm n) :=
  Fm.ex (preserves (Syn.shift p) (Syn.shift Y) (Syn.shift B) (var 0) (Syn.shift m))
ipra_subst invariant [subst_preserves,Syn.shift_subst,Syn.subst_shift]

def admits (p Y m : PTm n) :=
  Fm.ex (invariant (Syn.shift p) (Syn.shift Y) (var 0) (Syn.shift m))
ipra_subst admits [subst_invariant,Syn.shift_subst,Syn.subst_shift]

theorem offer (p Y B U m : PTm n) (h : Γ ⊢[PRAAx] preserves p Y B U m) :
    Γ ⊢[PRAAx] admits p Y m := by
  have f : Γ ⊢[PRAAx] invariant p Y B m := by
    refine .exI U ?_
    simpa only [subst_preserves,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h
  refine .exI B ?_
  simpa only [subst_invariant,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using f

theorem of_settled (p Y m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] settled p Y m j) :
    Γ ⊢[PRAAx] admits p Y m := by
  let B := run p Y m j
  exact offer p Y B (coords B (product Y B m) m) m (.andI h.andE₁
    (stable _ _ _ _ hp h.andE₁ h.andE₂))

theorem mixed (p A Y m r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] central (lift A m) (lift Y m) m)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A m)
    (h : Γ ⊢[PRAAx] admits p Y m) :
    Γ ⊢[PRAAx] localTrace p (lift A m) (lift Y m) m r s := by
  ipra_obtain b := h with [hp,k,a] using [subst_prime,subst_central,subst_satisfiesMonic,subst_lift,subst_localTrace]
  ipra_obtain w := b with [hp,k,a] using [subst_prime,subst_central,subst_satisfiesMonic,subst_lift,subst_localTrace]
  exact traces _ _ _ _ _ _ _ _ hp (SpreadMatrixTrace.flip k) a w

#print axioms offer
#print axioms of_settled
#print axioms mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
