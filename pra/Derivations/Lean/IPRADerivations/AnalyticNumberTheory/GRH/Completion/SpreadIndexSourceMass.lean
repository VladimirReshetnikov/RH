import IPRADerivations.Foundations.SignedFloorMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedPrice

/-! # The unweighted source error in the corrected table

The translated numerator used for signed floor retains the original
positive numerator. Each class or unit contribution is thus covered
by the positive part of the corrected table and one extra denominator
per row. This uses neither positivity of the net gain nor an estimate
for the negative channel. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedFloor (masked_numerator_bound zfloor)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedPrice (corrected demandAt)
open TerminalGainPrice (at_variable charge)
open TerminalGainWeight (mask size)
open TerminalOriginalPrimeExponent (SourceData)
open private rounded_at from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceRate
open private mask_le from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain

variable {Γ : List (Fm PTm 1)} (s : SourceData) (E : ZB) (r S : PTm 1)

private theorem positive_channel (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] le one S) :
    let a : ZT 2 := ⟨s.signed.pos,s.signed.neg⟩
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s.far) ⟶
      le (zfloor (a.subst ![var 0,Syn.shift (var 0 : PTm 1)]) (Syn.shift (scale s))).pos
        (inst2 (corrected s E r S).pos (var 0) (Syn.shift (var 0 : PTm 1)))) := by
  intro a
  have same : a.subst ![var 0,Syn.shift (var 0 : PTm 1)] = a := by
    change (⟨inst2 a.pos (var 0) (var 1),inst2 a.neg (var 0) (var 1)⟩ : ZT 2) = a
    rw [inst2_vars,inst2_vars]
  rw [same,← rounded_at s]
  have times := Common.one_le_mul _ _ Common.one_le_two hr
  ipra_enter [_hi] with [times,hs]
  change _ ⊢[PRAAx] le (inst2 s.rounded.pos (var 0) (var 1))
    (inst2 (addBody (s.rounded.pos * scalarAt (two*r) (var 1) * scalarAt S (var 1)) E.neg)
      (var 0) (var 1))
  rw [inst2_addBody,inst2_vars,inst2_vars,inst2_vars,
    show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl,TerminalWeightedWitness.read,
    TerminalWeightedWitness.read]
  simp only [Syn.shift,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
  exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ times)) (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ hs)) (le_add_right _ _))

theorem raw_mass (N : PTm 1)
    (hf : Γ ⊢[PRAAx] le one s.baseLogDen) (hr : Γ ⊢[PRAAx] le one r)
    (hs : Γ ⊢[PRAAx] le one S) (hn : Γ ⊢[PRAAx] le s.far N) :
    Γ ⊢[PRAAx] le (s.lifts*primeSum s mask)
      (two*fact s.far*(size (corrected s E r S) N (var 0) + s.far)) := by
  let t := (corrected s E r S).pos
  let x : PTm 1 := var 0
  have hF := Common.one_le_mul _ _ hf hf
  have hd : Γ ⊢[PRAAx] le one (scale s) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _)) hF
  have raw := masked_numerator_bound (x := x) ⟨s.signed.pos,s.signed.neg⟩ mask t hd
    (.allI (.impI (mask_le _ _))) (positive_channel s E r S hr hs)
  have eq := TerminalOriginalGainTranspose.transpose (Γ := Γ) s mask s.far x
  simp only [x,at_variable] at eq
  have upper : Γ ⊢[PRAAx] le (ap2 (sumF (t*mask)) s.far x) (size (corrected s E r S) N x) := by
    refine le_trans ?_ (le_add_left _ _)
    change Γ ⊢[PRAAx] le _ (ap2 (sumF (t*mask)) N x)
    have a := (congrAp2 (sumF (t*mask)) (eq_add_of_le hn) (.eqRefl x)).eqTrans (sum_split _ _ _ _)
    exact le_congr (.eqRefl _) a.eqSymm (le_add_right _ _)
  apply Common.mul_cancel_le hF
  dsimp only [scale,TerminalOriginalPrimeLoss.denominator,x] at raw
  dsimp only [x] at upper
  unfold primeSum
  ipra_le sl raw + 𝔞 (two*fact s.far*(s.baseLogDen*s.baseLogDen)) * sl upper with natEq eq

theorem unweighted_demand (D N : PTm 1)
    (hf : Γ ⊢[PRAAx] le one s.baseLogDen) (hr : Γ ⊢[PRAAx] le one r)
    (hs : Γ ⊢[PRAAx] le one S) (hn : Γ ⊢[PRAAx] le s.far N)
    (hd : Γ ⊢[PRAAx] le one D) (cover : Γ ⊢[PRAAx] le (fact s.far*s.far) D) :
    Γ ⊢[PRAAx] le (s.lifts*primeSum s mask) (demandAt s E r S D N) := by
  let T := size (corrected s E r S) N (var 0)
  have hF : Γ ⊢[PRAAx] le (fact s.far) D := by
    ipra_cases zero_or_succ s.far as [hz,pos] with [hd,cover]
    · unfold fact
      ipra_rw [hz,fact_zero zero]
      exact hd
    · exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left _ (Order.zero_lt_of_eq_succ pos))) cover
  have sizeBound : Γ ⊢[PRAAx] le (two*T+two) (num 10+num 4*T) := by ipra_le!
  refine le_trans (raw_mass s E r S N hf hr hs hn) (le_trans ?_ (mul_le_mul_right D sizeBound))
  have price := add_le_add₂ (mul_le_mul_left (two*T) hF) (mul_le_mul_left two cover)
  exact le_congr (by ipra_ring) (by ipra_ring) price

#print axioms raw_mass
#print axioms unweighted_demand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain
