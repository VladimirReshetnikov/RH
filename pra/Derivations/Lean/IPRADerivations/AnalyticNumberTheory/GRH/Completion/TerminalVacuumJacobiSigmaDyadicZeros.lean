import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicTest

/-! Exact lattice criterion for signed points of dyadic order on an arbitrary mesh. The complementary test has a single primitive recursive height and involves no infinite equality. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicZeros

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def criterion (B d H T U : PTm n) (a b : ZT n) :=
  Fm.iff (vanishes B d H a b) (lattice B a b) ⋏
    Fm.iff (certified B d H T U a b) (neg (lattice B a b))

theorem classify (B d H T U : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] killed (two*B) T a) (hu : Γ ⊢[PRAAx] killed (two*B) U b) :
    Γ ⊢[PRAAx] criterion B d H T U a b := by
  have h := TerminalVacuumJacobiSigmaDyadicTest.decide B d H T U a b hB hd ht hu
  have hf := sigma_name B d H a b hB hd
  refine .andI (.andI (.impI ?_) (.impI (zero_at B d H a b hB.wk hd.wk Prf.hyp0)))
    (.andI (.impI (.impI ?_)) (.impI (certify B d H T U a b hB.wk hd.wk ht.wk hu.wk Prf.hyp0)))
  · refine .orE h.wk Prf.hyp0 ?_
    exact .botE _ ((excludes_zero _ _ _ zero hf.wk.wk Prf.hyp0).impE Prf.hyp1)
  · exact (excludes_zero _ _ _ zero hf.wk.wk Prf.hyp1).impE
      (zero_at B d H a b hB.wk.wk hd.wk.wk Prf.hyp0)

def law (B d H T U : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d ⋏ killed (two*B) T a ⋏ killed (two*B) U b) ⟶
    criterion B d H T U a b

theorem result (B d H T U : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] law B d H T U a b :=
  .impI (classify B d H T U a b Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂)

theorem torsion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (law (var 0) (var 1) (var 2) (var 3) (var 4) ⟨var 5,var 6⟩ ⟨var 7,var 8⟩) :=
  closeUniv 9 (result _ _ _ _ _ _ _)

#print axioms classify
#print axioms result
#print axioms torsion_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicZeros
