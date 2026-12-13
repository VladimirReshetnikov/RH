import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicDeterminant

/-! Complete signed fiber and interpolation determinant tests on power-of-two meshes. The inverse program in the separated case is fixed before any further observation. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicFiberLaw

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
open TerminalVacuumJacobiSigmaDyadicDeterminant (singular regular)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameReciprocal (nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (B d H T : PTm n) (a b x y : ZT n) :=
  nameData (succ (TerminalVacuumJacobiSigmaDyadicKernel.height B d H T a b x y)) (det B d H x y a b)

def law (T d H : PTm n) (a b x y : ZT n) :=
  let B := unit T
  let D := det B d H x y a b
  let I := inverse B d H (succ T) a b x y
  le (num 5) d ⟶ fibers B d H (succ T) a b x y ⋏
    TerminalVacuumJacobiSigmaDyadicDeterminant.criterion B d H (succ T) a b x y ⋏
    (neg (same B a b x y) ⟶ pointCN (nameF detF) I ⋏
      crossEquivalent (multiplyF detF (nameF detF)) oneF (multiplyData detF (nameF detF) D I) D)

theorem result (T d H : PTm n) (a b x y : ZT n) :
    Γ ⊢[PRAAx] law T d H a b x y := by
  let B := unit T
  let Δ := le (num 5) d :: Γ
  have hB := unit_positive (Γ := Δ) T
  have hd : Δ ⊢[PRAAx] le (num 5) d := Prf.hyp0
  have ha : Δ ⊢[PRAAx] torsion B (succ T) a b := .andI (all_killed T a) (all_killed T b)
  have hx : Δ ⊢[PRAAx] torsion B (succ T) x y := .andI (all_killed T x) (all_killed T y)
  have f := TerminalVacuumJacobiSigmaDyadicFibers.classify B d H (succ T) a b x y hB hd ha hx
  have g := TerminalVacuumJacobiSigmaDyadicDeterminant.classify B d H (succ T) a b x y hB hd ha hx
  have hn := det_name B d H x y a b hB hd
  refine .impI (.andI f (.andI g (.impI ?_)))
  have h : neg (same B a b x y) :: Δ ⊢[PRAAx] neg (same B a b x y) := Prf.hyp0
  have hi := g.andE₂.andE₂.wk.impE h
  exact .andI (name_fast _ _ _ hn.wk hi) (product_one _ _ _ hn.wk hi)

theorem fibers_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (law (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩) :=
  closeUniv 11 (result _ _ _ _ _ _ _)

#print axioms result
#print axioms fibers_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicFiberLaw
