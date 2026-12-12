import IPRADerivations.DiophantineNumberTheory.SignedEuclidean
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! For the coordinate Riemann pairing on the two period rows, a
`2*N` lattice displacement has an even pairing with the torsion point.
The original finite root sample of that phase is exactly one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodPhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (borrow residue remainder subst_residue)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalReciprocal (qone)
open RationalIntegerNormalization (normalize normalize_integer integerCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairing (a b u v : ZT n) := a*v-b*u

def phaseIndex (a b u v : ZT n) := ZT.ofNat two*(-pairing a b u v)

def displacedPairing (N : PTm n) (a b u v : ZT n) :=
  pairing a b (ZT.ofNat (two*N)*u) (ZT.ofNat (two*N)*v)

private theorem signed_even_residue (a : ZT n) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat two*a) two ≐ zero := by
  have p : Γ ⊢[PRAAx] (ZT.ofNat two*a).pos ≐ two*a.pos := by
    change Γ ⊢[PRAAx] two*a.pos+zero*a.neg ≐ two*a.pos
    ipra_ring
  have q : Γ ⊢[PRAAx] (ZT.ofNat two*a).neg ≐ two*a.neg := by
    change Γ ⊢[PRAAx] two*a.neg+zero*a.pos ≐ two*a.neg
    ipra_ring
  have zeroRem (w : PTm n) : Γ ⊢[PRAAx] rem (two*w) two ≐ zero :=
    (div_mod_unique_at (.eqRefl two) (by ipra_ring : Γ ⊢[PRAAx] two*w ≐ two*w+zero)
      (zero_lt_succ one)).andE₂
  have atZero : Γ ⊢[PRAAx] remainder (ZT.ofNat two*a) two ≐ residue zero zero two := by
    unfold remainder
    ipra_congr (residue (var 0) (var 1) two : PTm 2)
      with [(congrAp2 remF p (.eqRefl two)).eqTrans (zeroRem _),
        (congrAp2 remF q (.eqRefl two)).eqTrans (zeroRem _)] using [subst_residue]
  have br : Γ ⊢[PRAAx] borrow zero zero ≐ zero :=
    (Common.congrSg (monus_zero _)).eqTrans Signum.sg_zero
  have r₀ : Γ ⊢[PRAAx] residue zero zero two ≐ zero := by
    unfold residue
    exact (monus_zero _).eqTrans
      ((congrAdd (.eqRefl zero) ((congrMul br (.eqRefl two)).eqTrans (zero_mul _))).eqTrans (add_zero _))
  exact atZero.eqTrans r₀

/-- Both signed coordinates of the cleared torsion point participate in
the integral alternating pairing. The displaced pairing over N is
the literal code of twice that signed integer. -/
theorem even_pairing (N : PTm n) (a b u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] normalize (displacedPairing N a b u v) N ≐ integerCode (-phaseIndex a b u v) :=
  normalize_integer _ _ _ hN (by ipra_lc [displacedPairing,pairing,phaseIndex])

/-- An integral alternating pairing kills the twist phase at every
observation, including arbitrary signs and a zero pairing. -/
theorem unit_phase (p : PTm n) (a b u v : ZT n) :
    Γ ⊢[PRAAx] rootSample p two (remainder (phaseIndex a b u v) two) ≐ qone := by
  have e : Γ ⊢[PRAAx] rootSample p two (remainder (phaseIndex a b u v) two) ≐ rootSample p two zero := by
    unfold phaseIndex
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl two,signed_even_residue _] using [subst_rootSample]
  exact e.eqTrans (ChangedLevelPrimeIdentity.root_at_zero p two Common.one_le_two)

#print axioms even_pairing
#print axioms unit_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodPhase
