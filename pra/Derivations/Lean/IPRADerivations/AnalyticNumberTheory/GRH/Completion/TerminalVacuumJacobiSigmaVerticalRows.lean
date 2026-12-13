import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandVertical

/-! Every nonintegral vertical coordinate has an explicit finite sigma reciprocal on every mesh. The remaining zero problem lies entirely on integral rows. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaVerticalRows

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (B d H : PTm n) (a b : ZT n) :=
  let i := exponent (two*B) b
  let k := TerminalVacuumJacobiSigmaHalfVertical.height B d H (times i a) (times i b)
  TerminalVacuumJacobiSigmaDoubleDescent.height B d H i k a b

theorem middle (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] band (two*B) b) :
    Γ ⊢[PRAAx] apart sigmaF (TerminalVacuumJacobiSigmaHalfVertical.height B d H a b) (sigma B d H a b) := by
  have k := excludes (two*B) d (halfAddress B a) b (Common.one_le_mul _ _ Common.one_le_two hB) hd h
  exact .orE (alternative B d H a b hB hd) Prf.hyp0 (.botE _ (k.wk.impE Prf.hyp0))

theorem reciprocal (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] le one (remainder b (two*B))) :
    Γ ⊢[PRAAx] apart sigmaF (height B d H a b) (sigma B d H a b) := by
  let i := exponent (two*B) b
  have hm := TerminalVacuumJacobiSigmaBandSelection.hit (two*B) b
    (Common.one_le_mul _ _ Common.one_le_two hB) h
  exact descend B d H i _ a b hB hd (middle B d H (times i a) (times i b) hB hd hm)

theorem integral (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] remainder b (two*B) ≐ zero := by
  refine .orE (lt_or_le zero (remainder b (two*B))) ?_ (le_antisymm Prf.hyp0 (zero_le _))
  exact .botE _ ((excludes_zero _ _ _ zero (sigma_name B d H a b hB.wk hd.wk)
    (reciprocal B d H a b hB.wk hd.wk Prf.hyp0)).impE hz.wk)

theorem remaining (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] lattice B a b ⋎ horizontal B d a b := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  let i := exponent (two*B) b
  refine .orE (locate B d H a b hB hd hz) (.orI₁ Prf.hyp0) (.orE Prf.hyp0 ?_ (.orI₂ Prf.hyp0))
  exact .botE _ ((excludes (two*B) d (halfAddress B (times i a)) (times i b) hN.wk.wk hd.wk.wk
    Prf.hyp0.andE₁).impE Prf.hyp0.andE₂)

#print axioms middle
#print axioms reciprocal
#print axioms integral
#print axioms remaining

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaVerticalRows
