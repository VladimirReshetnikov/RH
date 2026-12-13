import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityWaves

/-! A full turn preserves a TerminalVacuumJacobiSigmaParityWaves.mode product and a half turn negates it whenever the total energy agrees. -/

set_option autoImplicit false
set_option maxHeartbeats 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityJoin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiSigmaReflectPhase (antipode)
open TerminalVacuumJacobiSummand (phaseOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same (f g : PR 2) (x y z t : PTm n)
    (first : Γ ⊢[PRAAx] crossEquivalent f g x y)
    (last : Γ ⊢[PRAAx] crossEquivalent f g z t)
    (mid : Γ ⊢[PRAAx] crossEquivalent g g y t) :
    Γ ⊢[PRAAx] crossEquivalent f f x z :=
  cross_trans f g f x y z first (cross_trans g g f y t z mid (cross_symm f g z t last))

private theorem flip (f g : PR 2) (x y z t : PTm n)
    (first : Γ ⊢[PRAAx] crossEquivalent f g x y)
    (last : Γ ⊢[PRAAx] crossEquivalent f g z t)
    (mid : Γ ⊢[PRAAx] crossEquivalent g (negativeF g) y (negativeData t)) :
    Γ ⊢[PRAAx] crossEquivalent f (negativeF f) x (negativeData z) :=
  cross_trans f g (negativeF f) x y (negativeData z) first
    (cross_trans g (negativeF g) (negativeF f) y (negativeData t) (negativeData z)
      mid (NameTactics.negative_cross (cross_symm f g z t last)))

private theorem cut (i j k : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (i-(ZT.ofNat zero+j)) k) :
    Γ ⊢[PRAAx] ZT.eq (i-j) k := by ipra_lc ZT.toZ_eq h

theorem preserve (N d A B C D : PTm n) (i j v w k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (radial : Γ ⊢[PRAAx] A+B ≐ C+D)
    (phase : Γ ⊢[PRAAx] ZT.eq (i+j-(ZT.ofNat zero+(v+w))) (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] crossEquivalent TerminalVacuumJacobiSigmaParityWaves.pairF TerminalVacuumJacobiSigmaParityWaves.pairF (TerminalVacuumJacobiSigmaParityWaves.pair N d A B i j) (TerminalVacuumJacobiSigmaParityWaves.pair N d C D v w) := by
  exact same TerminalVacuumJacobiSigmaParityWaves.pairF TerminalVacuumJacobiSigmaParityWaves.modeF (TerminalVacuumJacobiSigmaParityWaves.pair N d A B i j) (TerminalVacuumJacobiSigmaParityWaves.mode N d (C+D) (i+j))
    (TerminalVacuumJacobiSigmaParityWaves.pair N d C D v w) (TerminalVacuumJacobiSigmaParityWaves.mode N d (C+D) (v+w))
    (TerminalVacuumJacobiSigmaParityWaves.merge N d A B (C+D) i j hN hd radial)
    (TerminalVacuumJacobiSigmaParityWaves.merge N d C D (C+D) v w hN hd (.eqRefl _))
    (TerminalVacuumJacobiSigmaParityWaves.equal N d (C+D) (i+j) (v+w) k hN hd (cut _ _ _ phase))

theorem reverse_sign (N d A B C D : PTm n) (i j v w k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (radial : Γ ⊢[PRAAx] A+B ≐ C+D)
    (phase : Γ ⊢[PRAAx] ZT.eq (i+j-(antipode N+(v+w))) (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] crossEquivalent TerminalVacuumJacobiSigmaParityWaves.pairF (negativeF TerminalVacuumJacobiSigmaParityWaves.pairF) (TerminalVacuumJacobiSigmaParityWaves.pair N d A B i j) (negativeData (TerminalVacuumJacobiSigmaParityWaves.pair N d C D v w)) := by
  exact flip TerminalVacuumJacobiSigmaParityWaves.pairF TerminalVacuumJacobiSigmaParityWaves.modeF (TerminalVacuumJacobiSigmaParityWaves.pair N d A B i j) (TerminalVacuumJacobiSigmaParityWaves.mode N d (C+D) (i+j))
    (TerminalVacuumJacobiSigmaParityWaves.pair N d C D v w) (TerminalVacuumJacobiSigmaParityWaves.mode N d (C+D) (v+w))
    (TerminalVacuumJacobiSigmaParityWaves.merge N d A B (C+D) i j hN hd radial)
    (TerminalVacuumJacobiSigmaParityWaves.merge N d C D (C+D) v w hN hd (.eqRefl _))
    (TerminalVacuumJacobiSigmaParityWaves.opposite N d (C+D) (i+j) (v+w) k hN hd phase)

#print axioms preserve
#print axioms reverse_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityJoin
