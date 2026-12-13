import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelScalar

/-! Let t = −1/2. The two columns K(t,z)/σ(t)² and σ(z)²/σ(t)²
take the values (1,0) and (0,1) respectively at the nodes 0 and t. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelColumns

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero diagonal)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name scale_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def columnF := multiplyF scaleF kernelF
def originColumn (B d H : PTm n) (a b : ZT n) :=
  multiplyData scaleF kernelF (scale B d H) (kernel B d H (halfPoint B) o a b)
def halfColumn (B d H : PTm n) (a b : ZT n) :=
  multiplyData scaleF kernelF (scale B d H) (square B d H a b)

theorem origin_name (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN columnF (originColumn B d H a b) :=
  multiply_fast _ _ _ _ (scale_name _ _ _ hB hd) (kernel_name _ _ _ _ _ _ _ hB hd)

theorem half_name (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN columnF (halfColumn B d H a b) :=
  multiply_fast _ _ _ _ (scale_name _ _ _ hB hd) (square_name _ _ _ _ _ hB hd)

theorem origin_at_origin (B d H z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent columnF oneF (originColumn B d H o o) z :=
  cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross (scale_name B d H hB hd)
    (right_zero B d H (halfPoint B) o hB hd)) (scale_unit B d H z hB hd)

theorem origin_at_half (B d H z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent columnF zeroF (originColumn B d H (halfPoint B) o) z := by
  ipra_name_ring with [scale_name B d H hB hd,diagonal B d H z (halfPoint B) o hB hd]
    using [columnF,originColumn]

theorem half_at_origin (B d H z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent columnF zeroF (halfColumn B d H o o) z := by
  have vanish := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (right_zero B d H o o hB hd))
    (diagonal B d H z o o hB hd)
  ipra_name_ring with [scale_name B d H hB hd,vanish] using [columnF,halfColumn]

theorem half_at_half (B d H z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent columnF oneF (halfColumn B d H (halfPoint B) o) z :=
  scale_unit B d H z hB hd

#print axioms origin_name
#print axioms half_name
#print axioms origin_at_origin
#print axioms origin_at_half
#print axioms half_at_origin
#print axioms half_at_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelColumns
