import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaVerticalRows

/-! Vertical classification on arbitrary grids. Every actual zero has an explicit integral vertical witness and is either a lattice point or yields the horizontal three-mode cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaVerticalLaw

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
open TerminalVacuumJacobiSigmaBandVertical (excludes)
open TerminalVacuumJacobiSigmaBandObstruction (horizontal locate)
open TerminalVacuumJacobiSigmaVerticalRows (reciprocal integral remaining)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def law (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶
    (le one (remainder b (two*B)) ⟶ apart sigmaF
      (TerminalVacuumJacobiSigmaVerticalRows.height B d H a b) (sigma B d H a b)) ⋏
    (vanishes B d H a b ⟶ (remainder b (two*B) ≐ zero) ⋏
      ZT.eq b (ZT.ofNat (two*B)*quotient b (two*B)) ⋏
      (lattice B a b ⋎ horizontal B d a b))

theorem result (B d H : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] law B d H a b := by
  refine .impI (.andI (.impI (reciprocal B d H a b Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0)) (.impI ?_))
  let Δ := vanishes B d H a b :: (le one B ⋏ le (num 5) d) :: Γ
  have hB : Δ ⊢[PRAAx] le one B := Prf.hyp1.andE₁
  have hd : Δ ⊢[PRAAx] le (num 5) d := Prf.hyp1.andE₂
  have v := integral B d H a b hB hd Prf.hyp0
  exact .andI v (.andI (multiple (two*B) b (Common.one_le_mul _ _ Common.one_le_two hB) v)
    (remaining B d H a b hB hd Prf.hyp0))

theorem vertical_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (law (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩) :=
  closeUniv 7 (result _ _ _ _ _)

#print axioms result
#print axioms vertical_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaVerticalLaw
