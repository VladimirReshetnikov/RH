import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartScale

/-! The unweighted section vanishes at the origin of every
positive mesh. Cancel the chart gauge at the origin by the native
inverse transition before applying the two fixed factors. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaMeshZero

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameReciprocal (product_one_left name_fast)
open GaussianNameRingLaws (zeroF oneF)
open TerminalVacuumJacobiChartOverlap (cF cData gF gData tF tData)
open TerminalVacuumJacobiChartTransitionInverse (inverseF inverseData height transition_apart)
open TerminalVacuumJacobiHermitianSection (factor_name factor_apart)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaName (twistedF twistedData twisted_name candidateF candidateData candidate_name)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSigmaShiftChart (shifted_chart)
open TerminalVacuumJacobiSigmaChartScale (shifted_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Z0" => ZT.ofNat zero

theorem twisted_zero (m d z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent twistedF zeroF (twistedData m d Z0 Z0) z := by
  let N := two*m
  let J := m*one
  let K := height d zero J
  let x := tData N d zero J
  let y := inverseData N d zero J
  let w := cData N d J (halfAddress m Z0) Z0
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hx := TerminalVacuumJacobiTransitionName.point_name N d zero J hN hd
  have hg := TerminalVacuumJacobiGaugeName.point_name N d J Z0 Z0 hN hd
  have ht := twisted_name m d Z0 Z0 hm hd
  have hw := TerminalVacuumJacobiGaugeValueName.point_name N d J (halfAddress m Z0) Z0 hN hd
  have same := TerminalVacuumJacobiChartOrigin.gauge_origin N d J hN hd
  have apart := transition_apart N d zero J hN hd
  have hi : Γ ⊢[PRAAx] pointCN inverseF y := name_fast tF K x hx apart
  have inv : Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF tF) oneF (multiplyData inverseF tF y x) x :=
    product_one_left tF K x hx apart
  have h := shifted_chart m d J Z0 Z0 hm hd
  dsimp only at h
  have invG : Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF gF) oneF
      (multiplyData inverseF gF y (gData N d J Z0 Z0)) x := by
    ipra_name_ring with [hx,hg,hi,same,inv] using [gData,gF,x,tData,tF]
  refine cross_trans _ (multiplyF inverseF cF) _ _ (multiplyData inverseF cF y w) _ ?_ ?_
  · ipra_name_ring with [GaussianNameEquivalence.cross_symm _ _ _ _ h,hg,ht,hw,hi,invG] using [w,N,cData,cF,gData,gF]
  · ipra_name_ring with [hi,hw,shifted_zero m d one z hm hd] using [w,N,J,cData,cF]

theorem candidate_zero (m d z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent candidateF zeroF (candidateData m d Z0 Z0) z := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hi : Γ ⊢[PRAAx] pointCN TerminalVacuumJacobiHermitianSection.inverseF
      (TerminalVacuumJacobiHermitianSection.inverseData (two*m) d Z0 Z0) :=
    name_fast tF _ _ (factor_name (two*m) d Z0 Z0 hN hd) (factor_apart (two*m) d Z0 Z0 hN hd)
  ipra_name_ring with [hi,twisted_name m d Z0 Z0 hm hd,twisted_zero m d z hm hd]
    using [candidateF,candidateData]

theorem sigma_zero (m d H z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF zeroF (sigma m d H Z0 Z0) z := by
  ipra_name_ring with [scalar_name d H hd,candidate_name m d Z0 Z0 hm hd,candidate_zero m d z hm hd]
    using [sigmaF,sigma]

#print axioms twisted_zero
#print axioms candidate_zero
#print axioms sigma_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaMeshZero
