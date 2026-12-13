import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicKernel

/-! Classify all projective fibers on dyadic torsion, with no proximity assumption. Equality is exactly agreement up to sign and translation. Outside those two classes the kernel has a computed reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicFibers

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem equal (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] same B a b x y) :
    Γ ⊢[PRAAx] coincident B d H a b x y := by
  have p := sigma_name B d H (x+a) (y+b) hB hd
  have q := sigma_name B d H (x-a) (y-b) hB hd
  refine .orE h ?_ ?_
  · have z := zero_at B d H (x+a) (y+b) hB.wk hd.wk (Γ := lattice B (x+a) (y+b) :: Γ) Prf.hyp0
    exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross z q.wk) (multiply_zero_left _ _ _ _)
  · have z := zero_at B d H (x-a) (y-b) hB.wk hd.wk (Γ := lattice B (x-a) (y-b) :: Γ) Prf.hyp0
    exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross p.wk z) (multiply_zero_right _ _ _ _)

def fibers (B d H T : PTm n) (a b x y : ZT n) :=
  Fm.iff (coincident B d H a b x y) (same B a b x y) ⋏
  Fm.iff (choices B d H a b x y) (same B a b x y) ⋏
  Fm.iff (apartKernel B d H T a b x y) (neg (same B a b x y))

theorem classify (B d H T : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] torsion B T a b) (hx : Γ ⊢[PRAAx] torsion B T x y) :
    Γ ⊢[PRAAx] fibers B d H T a b x y := by
  have h := TerminalVacuumJacobiSigmaDyadicKernel.split B d H T a b x y hB hd ha hx
  have hf := kernel_name B d H x y a b hB hd
  have p := TerminalVacuumJacobiSigmaKernelFiberLaw.classify B d H a b x y hB hd
  have c : Γ ⊢[PRAAx] Fm.iff (coincident B d H a b x y) (same B a b x y) := by
    refine .andI (.impI (.orE h.wk Prf.hyp0 ?_)) (.impI (equal B d H a b x y hB.wk hd.wk Prf.hyp0))
    exact .botE _ ((excludes_zero _ _ _ zero hf.wk.wk Prf.hyp0).impE Prf.hyp1)
  refine .andI c (.andI (.andI (.impI (c.andE₁.wk.impE (p.andE₂.wk.impE Prf.hyp0)))
    (.impI (p.andE₁.wk.impE (c.andE₂.wk.impE Prf.hyp0)))) ?_)
  exact .andI (.impI (.impI ((excludes_zero _ _ _ zero hf.wk.wk Prf.hyp1).impE
    (c.andE₂.wk.wk.impE Prf.hyp0))))
    (.impI (.orE h.wk (.botE _ (Prf.hyp1.impE Prf.hyp0)) Prf.hyp0))

#print axioms equal
#print axioms classify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicFibers
