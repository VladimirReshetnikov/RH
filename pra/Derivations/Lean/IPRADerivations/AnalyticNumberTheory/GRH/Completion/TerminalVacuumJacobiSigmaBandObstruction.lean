import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandThree

/-! A nonlattice zero forces a concrete three-mode cancellation in a middle third. The vertical test leaves the horizontal coordinate free. The horizontal test only occurs on integral rows. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandObstruction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumJacobiSigmaHalfWave (midway)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
open TerminalVacuumJacobiSigmaDyadicRemainder (residue_zero multiple detect)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open TerminalVacuumJacobiSigmaDoubleClock (subst_times)
open TerminalVacuumJacobiSigmaDyadicSearch (killed first previous found before change_index)
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaDyadicSelect (preserve)
open TerminalVacuumJacobiSigmaDoubleDescent (descend)
open TerminalVacuumJacobiSigmaHalfVertical (vertical)
open TerminalVacuumJacobiSigmaHalfHorizontal (horizontal)
open TerminalVacuumJacobiSigmaDyadicApart
  (verticalHeight horizontalHeight vertical_apart horizontal_apart)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes lattice_zero)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open TerminalVacuumJacobiSigmaDyadicTest (lattice certified zero_at certify)
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaBandSelection (exponent)
open TerminalVacuumJacobiSigmaBandThree (cancellation alternative)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fails (B d : PTm n) (a b : ZT n) :=
  cancellation (two*B) d (halfAddress B a) b

def vertical (B d : PTm n) (a b : ZT n) :=
  let i := exponent (two*B) b
  band (two*B) (times i b) ⋏ fails B d (times i a) (times i b)

def horizontal (B d : PTm n) (a b : ZT n) :=
  let i := exponent (two*B) a
  band (two*B) (times i a) ⋏ (remainder (times i b) (two*B) ≐ zero) ⋏
    fails B d (times i a) (times i b)

theorem obstruction (B d H i : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] fails B d (times i a) (times i b) := by
  refine .orE (alternative B d H (times i a) (times i b) hB hd) ?_ Prf.hyp0
  have hf := sigma_name B d H a b hB hd
  exact .botE _ ((excludes_zero _ _ _ zero hf.wk
    (descend B d H i _ a b hB.wk hd.wk Prf.hyp0)).impE hz.wk)

theorem locate (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] lattice B a b ⋎ vertical B d a b ⋎ horizontal B d a b := by
  let N := two*B
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hv := obstruction B d H (exponent N b) a b hB hd hz
  have hh := obstruction B d H (exponent N a) a b hB hd hz
  refine .orE (lt_or_le zero (remainder b N)) ?_ ?_
  · exact .orI₂ (.orI₁ (.andI (TerminalVacuumJacobiSigmaBandSelection.hit N b hN.wk Prf.hyp0) hv.wk))
  · have e : le (remainder b N) zero :: Γ ⊢[PRAAx] remainder b N ≐ zero :=
      le_antisymm Prf.hyp0 (zero_le _)
    refine .orE (lt_or_le zero (remainder a N)) ?_ ?_
    · exact .orI₂ (.orI₂ (.andI (TerminalVacuumJacobiSigmaBandSelection.hit N a hN.wk.wk Prf.hyp0)
        (.andI (preserve N (exponent N a) b hN.wk.wk e.wk) hh.wk.wk)))
    · exact .orI₁ (.andI (le_antisymm Prf.hyp0 (zero_le _)) e.wk)

def law (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d ⋏ vanishes B d H a b) ⟶
    lattice B a b ⋎ vertical B d a b ⋎ horizontal B d a b

theorem result (B d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] law B d H a b :=
  .impI (locate B d H a b Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂)

theorem obstruction_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (law (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩) :=
  closeUniv 7 (result _ _ _ _ _)

#print axioms obstruction
#print axioms locate
#print axioms result
#print axioms obstruction_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandObstruction
