import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicFibers

/-! The actual determinant of the two interpolation rows has an explicit reciprocal height exactly off the two signed diagonals on dyadic torsion. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicDeterminant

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
open TerminalVacuumJacobiSigmaKernel (kernel kernelF kernel_name)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident)
open TerminalVacuumJacobiSigmaDyadicMesh (all_killed)
open GaussianNameEquivalence (cross_trans)
open GaussianNameRingLaws (multiply_zero_left multiply_zero_right)
open GaussianNamedProductApartness (original_apart)
open TerminalVacuumJacobiSigmaDyadicKernel (same torsion apartKernel)
open TerminalVacuumJacobiSigmaKernelFiberLaw (choices)
open TerminalVacuumJacobiSigmaDyadicFibers (fibers)
open TerminalVacuumJacobiSigmaKernelAddition (addition)
open TerminalVacuumJacobiSigmaKernelDeterminant (detF det det_name)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNameRingLaws (zeroF)
open GaussianNamedApartnessTransport (transport)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def singular (B d H : PTm n) (a b x y : ZT n) :=
  crossEquivalent detF zeroF (det B d H x y a b) zero

def regular (B d H T : PTm n) (a b x y : ZT n) :=
  apart detF (succ (TerminalVacuumJacobiSigmaDyadicKernel.height B d H T a b x y))
    (det B d H x y a b)

def criterion (B d H T : PTm n) (a b x y : ZT n) :=
  Fm.iff (singular B d H a b x y) (same B a b x y) ⋏
  Fm.iff (regular B d H T a b x y) (neg (same B a b x y))

theorem classify (B d H T : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] torsion B T a b) (hx : Γ ⊢[PRAAx] torsion B T x y) :
    Γ ⊢[PRAAx] criterion B d H T a b x y := by
  have h := TerminalVacuumJacobiSigmaDyadicFibers.classify B d H T a b x y hB hd ha hx
  have eq := addition B d H x y a b hB hd
  have f := det_name B d H x y a b hB hd
  have e : Γ ⊢[PRAAx] Fm.iff (singular B d H a b x y) (same B a b x y) :=
    .andI (.impI (h.andE₁.andE₁.wk.impE (cross_trans _ _ _ _ _ _ eq.wk Prf.hyp0)))
      (.impI (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ eq.wk) (h.andE₁.andE₂.wk.impE Prf.hyp0)))
  exact .andI e (.andI (.impI (.impI ((excludes_zero _ _ _ zero f.wk.wk Prf.hyp1).impE
      (e.andE₂.wk.wk.impE Prf.hyp0))))
    (.impI (transport _ _ _ _ _ (h.andE₂.andE₂.andE₂.wk.impE Prf.hyp0) eq.wk)))

#print axioms classify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicDeterminant
