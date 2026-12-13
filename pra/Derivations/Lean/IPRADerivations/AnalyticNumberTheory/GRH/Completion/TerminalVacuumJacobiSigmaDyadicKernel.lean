import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelFiberLaw

/-! On the dyadic torsion subgroup the sigma kernel either has a finite reciprocal or its two arguments agree modulo lattice and sign. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicKernel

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def torsion (B T : PTm n) (a b : ZT n) := killed (two*B) T a ⋏ killed (two*B) T b

theorem combine (N T : PTm n) (a x : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] killed N T a) (hx : Γ ⊢[PRAAx] killed N T x) :
    Γ ⊢[PRAAx] killed N T (x+a) ⋏ killed N T (x-a) := by
  have p := multiple N (times T a) hN ha
  have q := multiple N (times T x) hN hx
  refine .andI (residue_zero N _ (quotient (times T x) N+quotient (times T a) N) hN ?_)
    (residue_zero N _ (quotient (times T x) N-quotient (times T a) N) hN ?_)
  · ipra_lc [times] ZT.toZ_eq q+ZT.toZ_eq p
  · ipra_lc [times] ZT.toZ_eq q-ZT.toZ_eq p

def same (B : PTm n) (a b x y : ZT n) :=
  lattice B (x+a) (y+b) ⋎ lattice B (x-a) (y-b)

def height (B d H T : PTm n) (a b x y : ZT n) :=
  GaussianNamedProductApartness.height
    (TerminalVacuumJacobiSigmaDyadicTest.height B d H T T (x+a) (y+b))
    (TerminalVacuumJacobiSigmaDyadicTest.height B d H T T (x-a) (y-b))

def apartKernel (B d H T : PTm n) (a b x y : ZT n) :=
  apart kernelF (height B d H T a b x y) (kernel B d H x y a b)

theorem split (B d H T : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] torsion B T a b) (hx : Γ ⊢[PRAAx] torsion B T x y) :
    Γ ⊢[PRAAx] same B a b x y ⋎ apartKernel B d H T a b x y := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have p := combine _ T a x hN ha.andE₁ hx.andE₁
  have q := combine _ T b y hN ha.andE₂ hx.andE₂
  have r := TerminalVacuumJacobiSigmaDyadicTest.decide B d H T T _ _ hB hd p.andE₁ q.andE₁
  have s := TerminalVacuumJacobiSigmaDyadicTest.decide B d H T T _ _ hB hd p.andE₂ q.andE₂
  refine .orE r (.orI₁ (.orI₁ Prf.hyp0)) (.orE s.wk (.orI₁ (.orI₂ Prf.hyp0)) (.orI₂ ?_))
  exact original_apart _ _ _ _ _ _ (sigma_name B d H (x+a) (y+b) hB.wk.wk hd.wk.wk)
    (sigma_name B d H (x-a) (y-b) hB.wk.wk hd.wk.wk) Prf.hyp1 Prf.hyp0

#print axioms combine
#print axioms split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicKernel
