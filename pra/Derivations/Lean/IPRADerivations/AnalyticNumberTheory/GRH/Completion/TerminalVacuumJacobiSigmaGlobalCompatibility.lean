import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalSolve

/-! At nodes in the same signed class, every degree-two section has the projective multiplier of the nodes. Given the first sample, the second sample is attained exactly when the data have this multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalCompatibility

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF oneF zero_fast one_fast multiply_zero_right)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroRatio (carries ratioF)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident witnesses)
open TerminalVacuumJacobiSigmaDyadicFibers (equal)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one excludes_zero)
open TerminalVacuumJacobiSigmaGlobalSolve (solution solve unique)
open TerminalVacuumJacobiSigmaGlobalLagrange (valueF value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def compatible (f p q : PR 2) (R U V : PTm n) :=
  crossEquivalent (multiplyF f p) q (multiplyData f p R U) V

theorem propagate (f g h : PR 2) (R P Q B d H : PTm n) (a b x y : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN g P) (hQ : Γ ⊢[PRAAx] pointCN h Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] carries f (linearF g h) R (linear g h P Q B d H a b) (linear g h P Q B d H x y) := by
  have m := cross_symm _ _ _ _ hr.andE₂.andE₁
  have l := cross_symm _ _ _ _ hr.andE₂.andE₂
  unfold carries
  ipra_name_ring with [hP,hQ,hr.andE₁,scale_name B d H hB hd,
    square_name B d H a b hB hd,kernel_name B d H (halfPoint B) o a b hB hd,m,l]
    using [linearF,linear,columnF,originColumn,halfColumn]

theorem necessary (f g h p q : PR 2) (R P Q U V B d H : PTm n) (a b x y : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN g P) (hQ : Γ ⊢[PRAAx] pointCN h Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] action f B d H R a b x y)
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF g h) p (linear g h P Q B d H a b) U)
    (hx : Γ ⊢[PRAAx] crossEquivalent (linearF g h) q (linear g h P Q B d H x y) V) :
    Γ ⊢[PRAAx] compatible f p q R U V :=
  cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross hr.andE₁ (cross_symm _ _ _ _ ha))
    (cross_trans _ _ _ _ _ _ (propagate _ _ _ _ _ _ _ _ _ _ _ _ _ hP hQ hB hd hr) hx)

theorem sufficient (f g h p q : PR 2) (R P Q U V B d H : PTm n) (a b x y : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN g P) (hQ : Γ ⊢[PRAAx] pointCN h Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] action f B d H R a b x y)
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF g h) p (linear g h P Q B d H a b) U)
    (hc : Γ ⊢[PRAAx] compatible f p q R U V) :
    Γ ⊢[PRAAx] crossEquivalent (linearF g h) q (linear g h P Q B d H x y) V :=
  cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (propagate _ _ _ _ _ _ _ _ _ _ _ _ _ hP hQ hB hd hr))
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross hr.andE₁ ha) hc)

#print axioms propagate
#print axioms necessary
#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalCompatibility
