import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicApart

/-! For dyadic torsion the lattice test gives a constructive dichotomy between vanishing and a successful finite reciprocal test. The two coordinates may have different annihilating powers. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicTest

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lattice (B : PTm n) (a b : ZT n) :=
  (remainder a (two*B) ≐ zero) ⋏ (remainder b (two*B) ≐ zero)

def height (B d H T U : PTm n) (a b : ZT n) :=
  GaussianNamedProductApartness.height (verticalHeight B d H U a b) (horizontalHeight B d H T a b)

def certified (B d H T U : PTm n) (a b : ZT n) :=
  apart sigmaF (height B d H T U a b) (sigma B d H a b)

theorem zero_at (B d H : PTm n) (a b : ZT n) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] lattice B a b) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  exact lattice_zero B d H a b _ _ hB hd (multiple _ a hN h.andE₁) (multiple _ b hN h.andE₂)

private theorem split (r : PTm n) :
    Γ ⊢[PRAAx] (r ≐ zero) ⋎ neg (r ≐ zero) :=
  .orE (zero_or_succ r) (.orI₁ Prf.hyp0)
    (.orI₂ (.impI (succ_ne_zero (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))))

theorem decide (B d H T U : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] killed (two*B) T a) (hu : Γ ⊢[PRAAx] killed (two*B) U b) :
    Γ ⊢[PRAAx] lattice B a b ⋎ certified B d H T U a b := by
  have hf := sigma_name B d H a b hB hd
  refine .orE (split (remainder b (two*B))) ?_ ?_
  · refine .orE (split (remainder a (two*B))) (.orI₁ (.andI Prf.hyp0 Prf.hyp1)) ?_
    exact .orI₂ (TerminalVacuumJacobiSigmaDoubleHeight.later sigmaF _ _ _ hf.wk.wk
      (horizontal_apart B d H T a b hB.wk.wk hd.wk.wk Prf.hyp0 Prf.hyp1 ht.wk.wk) (le_add_left _ _))
  · exact .orI₂ (TerminalVacuumJacobiSigmaDoubleHeight.later sigmaF _ _ _ hf.wk
      (vertical_apart B d H U a b hB.wk hd.wk Prf.hyp0 hu.wk) (le_add_right _ _))

theorem certify (B d H T U : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] killed (two*B) T a) (hu : Γ ⊢[PRAAx] killed (two*B) U b)
    (hn : Γ ⊢[PRAAx] neg (lattice B a b)) :
    Γ ⊢[PRAAx] certified B d H T U a b :=
  .orE (decide B d H T U a b hB hd ht hu) (.botE _ (hn.wk.impE Prf.hyp0)) Prf.hyp0

#print axioms zero_at
#print axioms decide
#print axioms certify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicTest
