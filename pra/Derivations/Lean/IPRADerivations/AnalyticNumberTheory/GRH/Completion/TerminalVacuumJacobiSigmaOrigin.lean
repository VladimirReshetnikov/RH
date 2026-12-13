import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNameCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHalfPeriodZero
import IPRADerivations.Core.AlgebraTactics

/-! The effective half-shifted sigma candidate vanishes at the
original mesh origin. Its phase and Hermitian factors remain
at the exact computed addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaOrigin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_trans cross_data_congr)
open GaussianNameReciprocal (name_fast)
open GaussianNameRingLaws (zeroF zero_fast multiply_zero_right)
open TerminalVacuumJacobiChartOverlap (jF jData tF)
open TerminalVacuumJacobiHermitianSection (inverseF inverseData factorHeight factorData factor_name factor_apart)
open TerminalVacuumJacobiNamedPhaseAdd (data name)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaName (twistedF twistedData candidateF candidateData twisted_name)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

private theorem multiply_zero_name (f g : PR 2) (x y z : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] crossEquivalent g zeroF y z) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) zeroF (multiplyData f g x y) z := by
  have mid := multiply_equivalent f f g zeroF x x y z hf hf hg (zero_fast z)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hf)) (cross_to_diagonal _ _ _ _ h)
  exact cross_trans _ _ _ _ _ _ mid (multiply_zero_right f x z z)

theorem twisted_zero (d z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent twistedF zeroF (twistedData one d Z0 Z0) z := by
  let a := halfAddress one (Z0 : ZT n)
  let N : PTm n := two*one
  let D := jData N d a Z0
  let D' := jData two d a Z0
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_mul _ _ Common.one_le_two (le_refl one)
  have atHalf : Γ ⊢[PRAAx] ZT.eq a Z1 := by ipra_lc [a,halfAddress]
  have coordinates := TerminalVacuumJacobiNameCoordinates.name_congr two d a Z1 Z0 Z0
    Common.one_le_two hd atHalf (by ipra_lc)
  have zero' := cross_trans _ _ _ _ _ _ coordinates (TerminalVacuumJacobiHalfPeriodZero.point_zero d z hd)
  have den : Γ ⊢[PRAAx] D' ≐ D := by
    change Γ ⊢[PRAAx] TerminalVacuumJacobiPointName.data two d ⟨a.pos,a.neg⟩ ⟨zero,zero⟩ ≐
      TerminalVacuumJacobiPointName.data (two*one) d ⟨a.pos,a.neg⟩ ⟨zero,zero⟩
    ipra_congr (TerminalVacuumJacobiPointName.data (var 0) (var 1) ⟨var 2,var 3⟩ ⟨var 4,var 5⟩ : PTm 6)
      with [(Common.mul_one_right two).eqSymm,.eqRefl d,.eqRefl a.pos,.eqRefl a.neg,.eqRefl zero,.eqRefl zero]
      using [TerminalVacuumJacobiPointName.subst_data,ZT.subst]
  have base := cross_data_congr jF zeroF D' D z z den (.eqRefl _) zero'
  have fast := TerminalVacuumJacobiPointName.point_name N d a Z0 hN hd
  exact multiply_zero_name nameF jF _ _ z (name _ _ (order_positive N hN)) fast base

/-- The primitive-recursive half-shifted sigma candidate has its
zero at the original origin, prior to derivative normalization. -/
theorem candidate_zero (d z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent candidateF zeroF (candidateData one d Z0 Z0) z := by
  let N : PTm n := two*one
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_mul _ _ Common.one_le_two (le_refl one)
  have hi := name_fast tF (factorHeight d Z0 Z0) (factorData N d Z0 Z0)
    (factor_name N d Z0 Z0 hN hd) (factor_apart N d Z0 Z0 hN hd)
  exact multiply_zero_name inverseF twistedF _ _ z hi (twisted_name one d Z0 Z0 (le_refl one) hd) (twisted_zero d z hd)

#print axioms twisted_zero
#print axioms candidate_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaOrigin
