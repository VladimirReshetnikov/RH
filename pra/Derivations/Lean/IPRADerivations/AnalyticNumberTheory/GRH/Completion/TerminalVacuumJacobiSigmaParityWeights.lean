import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityKernelFactor

/-! The products of four point weights agree in the three pairings in the Plücker relation. Group the two independent factors before permuting. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityWeights

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiSigmaParityBalance (balance)
local notation "PF" => TerminalVacuumJacobiSigmaParityBalance.prodF
local notation "timesName" => TerminalVacuumJacobiSigmaParityBalance.prod

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combine (g : PR 2) (x y z w : PTm n) :=
  timesName (PF g) (timesName g x y) (timesName g z w)

theorem alternate (g : PR 2) (x y z w : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN g x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] pointCN g z) (hw : Γ ⊢[PRAAx] pointCN g w) :
    Γ ⊢[PRAAx] crossEquivalent (PF (PF g)) (PF (PF g))
      (combine g y w z x) (combine g x y z w) := by
  ipra_name_ring with [hx,hy,hz,hw] using
    [combine,TerminalVacuumJacobiSigmaParityBalance.prodF,TerminalVacuumJacobiSigmaParityBalance.prod]

theorem outer (g : PR 2) (x y z w : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN g x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] pointCN g z) (hw : Γ ⊢[PRAAx] pointCN g w) :
    Γ ⊢[PRAAx] crossEquivalent (PF (PF g)) (PF (PF g))
      (combine g x w z y) (combine g x y z w) := by
  ipra_name_ring with [hx,hy,hz,hw] using
    [combine,TerminalVacuumJacobiSigmaParityBalance.prodF,TerminalVacuumJacobiSigmaParityBalance.prod]

def dressed (f g : PR 2) (x y a : PTm n) :=
  multiplyData (PF g) f (timesName g x y) a

theorem collect (f g : PR 2) (x y z w a b S : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN g x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] pointCN g z) (hw : Γ ⊢[PRAAx] pointCN g w)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (eq : Γ ⊢[PRAAx] crossEquivalent (PF (PF g)) (PF (PF g)) (combine g x y z w) S) :
    Γ ⊢[PRAAx] crossEquivalent (PF (multiplyF (PF g) f)) (multiplyF (PF (PF g)) (PF f))
      (timesName (multiplyF (PF g) f) (dressed f g x y a) (dressed f g z w b))
      (multiplyData (PF (PF g)) (PF f) S (timesName f a b)) := by
  have e := TerminalVacuumJacobiSigmaParityExchange.exchange _ _ _ _ _ _
    (multiply_fast _ _ _ _ hx hy) (multiply_fast _ _ _ _ hz hw) ha hb
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ e)
    (NameTactics.multiply_cross eq (multiply_fast _ _ _ _ ha hb))

#print axioms alternate
#print axioms outer
#print axioms collect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityWeights
