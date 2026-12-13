import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroSeparation

/-! One radius isolates every lattice zero, uniformly in the
mesh and translation. In the punctured neighborhood the original
sigma program has an explicit reciprocal height. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeIsolation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiSigmaChartRate (radius)
open TerminalVacuumJacobiSigmaIsolated (height sigma_apart)
open TerminalVacuumJacobiSigmaLatticeApart (cost transfer)
open TerminalVacuumJacobiSigmaLatticeDistance (offset distance atPoint at_point restore)
open TerminalVacuumJacobiSigmaLatticeInverse (inverse)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes lattice_zero)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def near (B d H : PTm n) (a b u v : ZT n) :=
  le (unit (radius d H one)*distance B a b u v) B

def anchor (B d H : PTm n) (a b u v : ZT n) :=
  let r := offset B a u
  let s := offset B b v
  cost (sigma B d H a b) (inverse B d H (height B d H r s) r s u v)

theorem punctured (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] near B d H a b u v)
    (step : Γ ⊢[PRAAx] le one (distance B a b u v)) :
    Γ ⊢[PRAAx] apart sigmaF (anchor B d H a b u v) (sigma B d H a b) := by
  let r := offset B a u
  let s := offset B b v
  have low := sigma_apart B d H r s hB hd hH step small
  exact transfer B d H _ r s u v a b hB hd low (restore B a u) (restore B b v)

theorem zero_only (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] near B d H a b u v) (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] atPoint B a b u v := by
  refine .orE (lt_or_le zero (distance B a b u v)) ?_ ?_
  · have low := punctured B d H a b u v (Γ := le one (distance B a b u v) :: Γ)
      hB.wk hd.wk hH.wk small.wk Prf.hyp0
    exact .botE _ ((excludes_zero _ _ _ zero (sigma_name B d H a b hB.wk hd.wk) low).impE hz.wk)
  · exact at_point B a b u v (le_antisymm Prf.hyp0 (zero_le _))

theorem zero_iff (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] near B d H a b u v) :
    Γ ⊢[PRAAx] Fm.iff (vanishes B d H a b) (atPoint B a b u v) :=
  .andI (.impI (zero_only B d H a b u v hB.wk hd.wk hH.wk small.wk Prf.hyp0))
    (.impI (lattice_zero B d H a b u v hB.wk hd.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms punctured
#print axioms zero_only
#print axioms zero_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeIsolation
