import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicZeros

/-! Unrestricted zero classification on every power-of-two mesh. The two Euclidean quotients supply the lattice witnesses and a single finite sample decides the complement. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicMesh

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
open TerminalVacuumJacobiSigmaDyadicZeros (criterion classify)
open TerminalVacuumJacobiSigmaLatticeDistance (atPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem all_killed (T : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] killed (two*unit T) (succ T) a := by
  have e : Γ ⊢[PRAAx] unit (succ T) ≐ unit T*two := pw_succ two T
  refine residue_zero _ _ a (Common.one_le_mul _ _ Common.one_le_two (unit_positive T)) ?_
  ipra_lc [times] ZT.toZ Γ a*natEq e

theorem grid (T d H : PTm n) (a b : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] criterion (unit T) d H (succ T) (succ T) a b :=
  classify _ _ _ _ _ _ _ (unit_positive T) hd (all_killed T a) (all_killed T b)

theorem locate (T d H : PTm n) (a b : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes (unit T) d H a b) :
    Γ ⊢[PRAAx] atPoint (unit T) a b (quotient a (two*unit T)) (quotient b (two*unit T)) := by
  have h := (grid T d H a b hd).andE₁.andE₁.impE hz
  have hN := Common.one_le_mul _ _ Common.one_le_two (unit_positive (Γ := Γ) T)
  exact .andI (multiple _ a hN h.andE₁) (multiple _ b hN h.andE₂)

def law (T d H : PTm n) (a b : ZT n) :=
  le (num 5) d ⟶ criterion (unit T) d H (succ T) (succ T) a b ⋏
    (vanishes (unit T) d H a b ⟶
      atPoint (unit T) a b (quotient a (two*unit T)) (quotient b (two*unit T)))

theorem result (T d H : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] law T d H a b :=
  .impI (.andI (grid T d H a b Prf.hyp0) (.impI (locate T d H a b Prf.hyp1 Prf.hyp0)))

theorem mesh_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (law (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩) :=
  closeUniv 7 (result _ _ _ _ _)

#print axioms all_killed
#print axioms grid
#print axioms locate
#print axioms result
#print axioms mesh_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicMesh
