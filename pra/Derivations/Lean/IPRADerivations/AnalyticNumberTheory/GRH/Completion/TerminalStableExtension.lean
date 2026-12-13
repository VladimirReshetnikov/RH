import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicMonic

/-! Adjoin an integral commuting generator to any rational lattice preserved by the other operator. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preserves (p Y B U m : PTm n) :=
  nonzero (determinant B m) ⋏ carries p (lift Y m) B B U m

ipra_subst preserves [subst_nonzero,subst_determinant,subst_carries,subst_lift]

theorem adjoin (p A Y B U m C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes A (lift Y m) m)
    (a : Γ ⊢[PRAAx] monic p A (unit m) m C)
    (w : Γ ⊢[PRAAx] preserves p Y B U m) :
    Γ ⊢[PRAAx] common p A Y (basis p A B m) m := by
  have b := w.andE₁
  have f := extend p A B m C hp b a.andE₁ (transfer _ _ _ _ a.andE₂)
  have g := inherit_map p A B m (lift Y m) U hp b k w.andE₂
  exact .andI (nonsingular _ _ _ _ hp b) (.andI (of_carries hp f) (of_carries hp g))

theorem simultaneous (p A Y B U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes A (lift Y m) m)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A m)
    (w : Γ ⊢[PRAAx] preserves p Y B U m) :
    Γ ⊢[PRAAx] common p A Y (basis p A B m) m := by
  ipra_obtain e := a with [hp,k,w] using [subst_prime,subst_commutes,subst_lift,subst_preserves,
    subst_common,TerminalLatticeSpan.subst_basis]
  exact adjoin _ _ _ _ _ _ _ hp k e w

theorem traces (p A Y B U m r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes A (lift Y m) m)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A m)
    (w : Γ ⊢[PRAAx] preserves p Y B U m) :
    Γ ⊢[PRAAx] localTrace p (lift A m) (lift Y m) m r s := by
  have h := simultaneous _ _ _ _ _ _ hp k a w
  unfold localTrace localLine
  ipra_enter [_hj,_hi] with [hp,h] using [subst_prime,subst_common,TerminalLatticeSpan.subst_basis,
    subst_lift,subst_qIntegral,subst_mixed]
  exact on_lattice _ _ _ _ _ _ _ hp h

#print axioms adjoin
#print axioms simultaneous
#print axioms traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
