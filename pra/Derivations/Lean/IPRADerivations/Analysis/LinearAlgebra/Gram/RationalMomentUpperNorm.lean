import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCoordinateNorms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentTransport

/-! # The open and minor estimates suffice at the largest allowed rate

The open-cell estimate has an extra factor four times a half power;
the full power pays for both. A minor pays at the identity rate.
Increasing this rate to the common ceiling covers a minor on a
diagonal row or on a mixed row of positive rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (guards)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Gauges.subst_peak)
open RationalMatrixFamilies (PairData)
open private change_rate from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentHalfPower

variable {n : ℕ} {Γ : List (Fm PTm n)} {a : MomentParameters n}
  {x : Cut n} {H Z : PTm n} {r : PairRow n}

def upperNorm (a : MomentParameters n) (r : PairRow n) (x : Cut n) (H Z : PTm n) :=
  (a.atLevel r).localSize x H Z a.m a.P a.upperDivisor (pw a.b (a.k*a.f))
    (a.cost*a.upperAmount)

theorem upper_of_open (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (estimate : Γ ⊢[PRAAx] a.openNorm x H Z) :
    Γ ⊢[PRAAx] a.upperNorm r x H Z := by
  have base := (guards _ _ _ _ _ _ _ h.andE₁.andE₁).andE₁
  have even := h.andE₂.andE₂.andE₂.andE₁
  have big := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (num 32000) (pw_one_le (Common.one_le_succ _) (num 9)))) h.andE₂.andE₂.andE₁
  have hk : Γ ⊢[PRAAx] le one (quo a.k two) := by ipra_le! with [big,even]
  have hf := h.andE₂.andE₁.andE₂.andE₂.andE₁
  have half : Γ ⊢[PRAAx] le (num 4) a.halfPower :=
    le_trans (le_trans (by ipra_le!) base) (le_base_pw (Common.one_le_mul _ _ hk hf))
  have absorb := le_congr (.eqRefl _) ((Common.pw_two _).eqSymm.eqTrans (square_half even))
    (mul_le_mul_right a.halfPower half)
  have main := change_rate (r := r) (Y := a.amount) price.andE₁
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (a.amount*a.divisor) absorb)) estimate
  exact PairData.rescale_size (a.upper_price h).andE₁
    (le_congr (.eqRefl _) (by unfold upperAmount; ipra_ring) price.andE₂) main

theorem upper_of_minor (h : Γ ⊢[PRAAx] a.clocks)
    (count : Γ ⊢[PRAAx] le (a.P*a.C) a.identityAmount)
    (estimate : Γ ⊢[PRAAx] a.minorNorm x H Z) :
    Γ ⊢[PRAAx] a.upperNorm r x H Z := by
  have hb := le_trans Common.one_le_two (a.base_room h).andE₁
  have hm := le_trans (pw_le_pw_exp hb (by ipra_le! : Γ ⊢[PRAAx] le (num 5) (num 19)))
    h.andE₂.andE₁.andE₂.andE₂.andE₂.andE₁
  have hv := pw_one_le (pw_one_le hb (a.k*a.f)) (num 4)
  refine PairData.rescale_size (a.upper_price h).andE₁ ?_ estimate
  exact le_trans (Common.mul_le_mul (pw_le_pw _ hm) count)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right a.upperAmount hv))


def coordinateNorm (a : MomentParameters n) (mixed : Bool)
    (r : PairRow n) (x : Cut n) (H Z : PTm n) :=
  r.coordinateSize mixed x H Z a.m a.P a.b a.upperDivisor (a.cost*a.identityAmount)
    (a.cost*a.upperAmount)

theorem coordinate_of_checks {mix : Bool} (h : Γ ⊢[PRAAx] a.clocks)
    (price : Γ ⊢[PRAAx] a.paid)
    (count : Γ ⊢[PRAAx] le (a.P*a.C) a.identityAmount)
    (cal : Γ ⊢[PRAAx] a.calibrated r)
    (test : Γ ⊢[PRAAx] a.termChecks mix r x H Z) :
    Γ ⊢[PRAAx] a.coordinateNorm mix r x H Z := by
  have norms : Γ ⊢[PRAAx] a.normChecks x H Z := by
    cases mix
    · exact test
    · exact test.andE₁
  have upper : Γ ⊢[PRAAx] a.upperNorm r x H Z := by
    ipra_rcases lt_or_le (pw a.N a.f*x.minor) x.term as large | small with [h,price,count,norms]
    · exact upper_of_open h price (norms.andE₁.impE large)
    · exact upper_of_minor h count (norms.andE₂.impE small)
  unfold calibrated at cal
  ipra_rcases cal as ⟨hk,hf,hm,hn⟩
  cases mix
  · dsimp only [coordinateNorm,PairRow.coordinateSize,PairRow.localSize,Cut.maximum,
      Bool.false_eq_true,if_false]
    ipra_rw* [hk,hf,hm,hn] using [PairData.subst_sizeTest,subst_peak]
    exact upper
  dsimp only [coordinateNorm,PairRow.coordinateSize,PairRow.localSize,PairRow.rank,PairRow.index,
    Cut.maximum,if_true]
  ipra_rw* [hk,hf,hm,hn] using [PairData.subst_sizeTest,subst_peak]
  ipra_rcases eq_or_ne (a.atLevel r).rank zero as zeroRank | pos with [h,count,upper,norms,test]
  · have small : ((a.atLevel r).rank ≐ zero) :: Γ ⊢[PRAAx] le x.term (pw a.N a.f*x.minor) := by
      ipra_rcases lt_or_le (pw a.N a.f*x.minor) x.term as large | small with [test,zeroRank]
      · exact .botE _ ((test.andE₂.impE large).impE zeroRank)
      exact small
    have hb := le_trans Common.one_le_two (a.base_room h).andE₁
    have hv := pw_one_le (pw_one_le hb (a.k*a.f)) (num 4)
    have flag := eqb_of_eq zeroRank
    ipra_rw [sel_one flag,sel_one flag] using [PairData.subst_sizeTest]
    exact PairData.rescale_size hv (mul_le_mul_left _ count) (norms.andE₂.impE small)
  have flag := eqb_of_ne pos
  ipra_rw [sel_zero flag,sel_zero flag] using [PairData.subst_sizeTest]
  exact upper

#print axioms upper_of_open
#print axioms upper_of_minor
#print axioms coordinate_of_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters
