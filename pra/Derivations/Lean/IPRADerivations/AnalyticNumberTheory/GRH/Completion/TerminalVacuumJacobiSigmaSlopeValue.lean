import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeRate

/-! The target derivative is the parity sign divided by the
Hermitian factor at the lattice vector. Give it an explicit
inverse at the fixed denominator one. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData inverseF inverseData factor_name)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaPeriodSign (signBit)
open TerminalVacuumJacobiSigmaPhaseInverse (inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev valueF := multiplyF phaseF inverseF
abbrev dualF := multiplyF phaseF tF

def value (d : PTm n) (u v : ZT n) :=
  multiplyData phaseF inverseF (data two (ZT.ofNat (signBit u v))) (inverseData one d u v)

def dual (d : PTm n) (u v : ZT n) :=
  multiplyData phaseF tF (data two (-ZT.ofNat (signBit u v))) (factorData one d u v)

theorem value_name (d : PTm n) (u v : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN valueF (value d u v) :=
  multiply_fast _ _ _ _ (name _ _ Common.one_le_two) (inverse_name _ _ _ _ (le_refl _) hd)

theorem dual_name (d : PTm n) (u v : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN dualF (dual d u v) :=
  multiply_fast _ _ _ _ (name _ _ Common.one_le_two) (factor_name _ _ _ _ (le_refl _) hd)

theorem value_unit (d : PTm n) (u v : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF valueF dualF) oneF
      (multiplyData valueF dualF (value d u v) (dual d u v)) zero := by
  let i := ZT.ofNat (signBit u v)
  ipra_name_ring with [name _ i Common.one_le_two,name _ (-i) Common.one_le_two,
    inverse two zero i Common.one_le_two,factor_name one d u v (le_refl _) hd,
    inverse_name one d u v (le_refl _) hd,inverse_pair one d u v (le_refl _) hd]
    using [valueF,dualF,value,dual,mulData,phaseF,i]

#print axioms value_name
#print axioms dual_name
#print axioms value_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeValue
