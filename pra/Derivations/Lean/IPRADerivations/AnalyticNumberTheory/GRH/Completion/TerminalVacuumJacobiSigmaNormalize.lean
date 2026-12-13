import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaShiftChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUniformUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianOrigin

/-! Normalize the original sigma section by one constant at the
half-period. The compensating weight equals one at the origin.
Its product with the section recovers the normalized local chart. -/

set_option autoImplicit false
set_option maxHeartbeats 385000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaNormalize

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameReciprocal (name_fast product_one_left)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiChartOverlap (tF tData gF gData)
open TerminalVacuumJacobiChartTransitionInverse (inverseF inverseData transition_apart)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiSigmaName (candidateF candidateData candidate_name twistedF twistedData twisted_name)
open TerminalVacuumJacobiSigmaShiftChart (weightedF weightedData weighted)
open TerminalVacuumJacobiSigmaUniformUnit (inverse_name)
open private factor_origin from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianOrigin

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Z0" => ZT.ofNat zero
local notation "iF" => TerminalVacuumJacobiSigmaChartZero.inverseF
local notation "iData" => TerminalVacuumJacobiSigmaChartZero.inverseData

def damping (d H : PTm n) := tData (two*one) d zero (one*H)
def undo (d H : PTm n) := inverseData (two*one) d zero (one*H)
def scalarF : PR 2 := multiplyF tF iF
def scalar (d H : PTm n) := multiplyData tF iF (damping d H) (iData d H)

def sigmaF : PR 2 := multiplyF scalarF candidateF
def sigma (m d H : PTm n) (u v : ZT n) :=
  multiplyData scalarF candidateF (scalar d H) (candidateData m d u v)

def weightF : PR 2 := multiplyF inverseF (multiplyF gF tF)
def weight (m d H : PTm n) (u v : ZT n) :=
  multiplyData inverseF (multiplyF gF tF) (undo d H)
    (multiplyData gF tF (gData (two*m) d (m*H) u v) (factorData (two*m) d u v))

private theorem base (n : ℕ) (Γ : List (Fm PTm n)) :
    Γ ⊢[PRAAx] le one (two*one) := Common.one_le_mul _ _ Common.one_le_two (le_refl one)

theorem damping_name (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN tF (damping d H) :=
  TerminalVacuumJacobiTransitionName.point_name _ _ _ _ (base n Γ) hd

theorem undo_name (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN inverseF (undo d H) :=
  name_fast _ _ _ (damping_name d H hd) (transition_apart _ _ _ _ (base n Γ) hd)

theorem undo_damping (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF tF) oneF
      (multiplyData inverseF tF (undo d H) (damping d H)) (damping d H) :=
  product_one_left _ _ _ (damping_name d H hd) (transition_apart _ _ _ _ (base n Γ) hd)

theorem sigma_name (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN sigmaF (sigma m d H u v) :=
  multiply_fast _ _ _ _ (multiply_fast _ _ _ _ (damping_name d H hd) (inverse_name d H hd))
    (candidate_name m d u v hm hd)

theorem weight_name (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN weightF (weight m d H u v) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  exact multiply_fast _ _ _ _ (undo_name d H hd) (multiply_fast _ _ _ _
    (TerminalVacuumJacobiGaugeName.point_name (two*m) d (m*H) u v hN hd)
    (factor_name (two*m) d u v hN hd))

theorem sigma_zero (d H z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF zeroF (sigma one d H Z0 Z0) z := by
  have hs : Γ ⊢[PRAAx] pointCN scalarF (scalar d H) :=
    multiply_fast _ _ _ _ (damping_name d H hd) (inverse_name d H hd)
  have hc := candidate_name one d Z0 Z0 (le_refl one) hd
  have h0 := TerminalVacuumJacobiSigmaOrigin.candidate_zero d z hd
  ipra_name_ring with [hs,hc,h0] using [sigmaF,sigma]

theorem weight_one (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent weightF oneF (weight one d H Z0 Z0) (damping d H) := by
  have hg := TerminalVacuumJacobiGaugeName.point_name (two*one) d (one*H) Z0 Z0 (base n Γ) hd
  have hf := factor_name (two*one) d Z0 Z0 (base n Γ) hd
  have t : Γ ⊢[PRAAx] crossEquivalent gF tF (gData (two*one) d (one*H) Z0 Z0) (damping d H) :=
    TerminalVacuumJacobiChartOrigin.gauge_origin _ _ _ (base n Γ) hd
  have w := factor_origin _ _ (damping d H) (base n Γ) hd
  ipra_name_ring with [hg,hf,t,w,damping_name d H hd,undo_name d H hd,undo_damping d H hd]
    using [weightF,weight,gData,gF]

#print axioms damping_name
#print axioms undo_name
#print axioms undo_damping
#print axioms sigma_name
#print axioms weight_name
#print axioms sigma_zero
#print axioms weight_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaNormalize
