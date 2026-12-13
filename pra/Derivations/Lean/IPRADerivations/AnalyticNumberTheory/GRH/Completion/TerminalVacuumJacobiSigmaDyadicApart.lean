import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicSelect

/-! Give finite sigma reciprocal heights for an arbitrary nonintegral dyadic vertical coordinate, and for an arbitrary nonintegral dyadic real coordinate on an integral row. The other coordinate in the first assertion is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicApart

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def verticalHeight (B d H T : PTm n) (a b : ZT n) :=
  let i := previous (two*B) T b
  let k := TerminalVacuumJacobiSigmaHalfVertical.height B d H (times i a) (times i b)
  TerminalVacuumJacobiSigmaDoubleDescent.height B d H i k a b

def horizontalHeight (B d H T : PTm n) (a b : ZT n) :=
  let i := previous (two*B) T a
  let k := TerminalVacuumJacobiSigmaHalfHorizontal.height B d H (times i a) (times i b)
  TerminalVacuumJacobiSigmaDoubleDescent.height B d H i k a b

theorem vertical_apart (B d H T : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (remainder b (two*B) ≐ zero))
    (ht : Γ ⊢[PRAAx] killed (two*B) T b) :
    Γ ⊢[PRAAx] apart sigmaF (verticalHeight B d H T a b) (sigma B d H a b) := by
  let i := previous (two*B) T b
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hm := TerminalVacuumJacobiSigmaDyadicSelect.select (two*B) T b hN hn ht
  exact descend B d H i _ a b hB hd (vertical B d H (times i a) (times i b) hB hd hm)

theorem horizontal_apart (B d H T : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (remainder a (two*B) ≐ zero))
    (hz : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ht : Γ ⊢[PRAAx] killed (two*B) T a) :
    Γ ⊢[PRAAx] apart sigmaF (horizontalHeight B d H T a b) (sigma B d H a b) := by
  let i := previous (two*B) T a
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hm := TerminalVacuumJacobiSigmaDyadicSelect.select (two*B) T a hN hn ht
  exact descend B d H i _ a b hB hd
    (horizontal B d H (times i a) (times i b) hB hd hm (preserve _ i b hN hz))

#print axioms vertical_apart
#print axioms horizontal_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicApart
