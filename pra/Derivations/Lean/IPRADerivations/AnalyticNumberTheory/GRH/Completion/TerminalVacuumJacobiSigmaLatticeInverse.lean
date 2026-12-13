import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeZero

/-! An explicit inverse at a translated point is the original
inverse times the return multiplier. Its code uses only the
original apartness height. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeInverse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNameReciprocal (nameF nameData apart name_fast product_one)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF undo undo_name multiplier_name multiplier_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseF := multiplyF multiplierF (nameF sigmaF)

def inverse (B d H k : PTm n) (a b u v : ZT n) :=
  multiplyData multiplierF (nameF sigmaF) (undo (two*B) d a b u v) (nameData k (sigma B d H a b))

def target (B d H : PTm n) (a b u v : ZT n) :=
  sigma B d H (displace (two*B) a u) (displace (two*B) b v)

theorem inverse_name (B d H k : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H a b)) :
    Γ ⊢[PRAAx] pointCN inverseF (inverse B d H k a b u v) :=
  multiply_fast _ _ _ _ (undo_name _ _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd)
    (name_fast _ _ _ (sigma_name _ _ _ _ _ hB hd) ha)

theorem inverse_correct (B d H k : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H a b)) :
    let x := target B d H a b u v
    let y := inverse B d H k a b u v
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sigmaF inverseF) oneF (multiplyData sigmaF inverseF x y) x := by
  intro x y
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hx := sigma_name B d H a b hB hd
  have hi := name_fast _ _ _ hx ha
  have turn := sigma_period B d H a b u v hB hd
  dsimp only at turn
  ipra_name_ring with [cross_symm _ _ _ _ turn,hx,hi,product_one _ _ _ hx ha,
    multiplier_name _ d a b u v hN hd,undo_name _ d a b u v hN hd,multiplier_unit _ d a b u v hN hd]
    using [inverseF,inverse,target,x,y]

#print axioms inverse_name
#print axioms inverse_correct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeInverse
