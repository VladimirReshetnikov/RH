import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPayload

/-! # A common positive lower bound for the response budget

Each quoted gain is at least one. A nonempty tuple list therefore
leaves at least the reciprocal of the two endpoint denominators
available for the error, independently of the observed column. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MixedRadix (Pl)
open RationalArgmin (rationalLE)
open RationalArithmetic (order_of_representations)
open RationalConvexSecants (multiply_natural_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalLogarithmRate (under_weaken under_one)
open RationalRepresentations (represents_multiply)
open TerminalGramProducer (ratio)
open TerminalLiftPayload (rates packed cost_at)
open TerminalLiftProduct (upper lower)
open TerminalLiftScaledRows (cost extra)
open TerminalLiftTuple (count)
open TerminalRateCeiling (top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

private theorem quote_floor (p W J D y e j : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    let x := pairT p (pairT J (packed W J D y e))
    let Z := s.withRates rates
    Γ ⊢[PRAAx] le (inst2 Z.den j x) (inst2 (PTm.num 4*Z.num) j x) := by
  intro x Z
  let Y := packed W J D y e
  have hc : Γ ⊢[PRAAx] le one (inst2 rates.pos j Y) :=
    le_congr (.eqRefl one) (cost_at j W J D y e).eqSymm (by ipra_le! using [cost,extra])
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (rates.val j Y - ZT.ofNat one) := by
    have rate : rates.val j Y = ZT.ofNat (inst2 rates.pos j Y) := by
      simp only [rates,ZB.val,ZB.ofNat,inst2,PTm.subst_zero]
      rfl
    rw [rate]
    ipra_zle sl hc
  have fit := TerminalRateCeiling.fits one one J _ hJ (under_weaken hJ (under_one J hJ) hz)
  rw [SumTactics.inst2_mul,SumTactics.inst2_num]
  ipra_rw [s.numerator_at rates j p J Y,s.denominator_at rates j p J Y]
  exact le_trans (le_congr (one_mul _) (Common.mul_one_right _) fit)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (by ipra_le!)))

private theorem bound_of_products (I H x k P Q : PTm n)
    (hi : Γ ⊢[PRAAx] le one I) (hh : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (hc : Γ ⊢[PRAAx] le one (count s.radix x k)) (hd : Γ ⊢[PRAAx] le one (Pl s.den k x))
    (h : Γ ⊢[PRAAx] le (Pl s.den k x) (Pl (PTm.num 4*s.num) k x)) :
    Γ ⊢[PRAAx] rationalLE (ratio one (Q*H)) (s.bound I H x k P Q) := by
  have hl : Γ ⊢[PRAAx] le one (lower s.den H k x) := Common.one_le_mul _ _ hh hd
  have a := multiply_natural_representation (count s.radix x k*count s.radix x k) _ _ _
    (normalize_preserves_value (ZT.ofNat (upper s.num I k x)) _ hl)
  have r := represents_multiply _ _ _ _ _ _ (normalize_preserves_value (ZT.ofNat P) _ hq) a
  have pos := Common.one_le_mul _ _ hq hh
  refine order_of_representations _ _ _ _ _ _ (normalize_preserves_value (ZT.ofNat one) _ pos)
    r pos (Common.one_le_mul _ _ hq hl) ?_
  have coeff := Common.one_le_mul _ _ hp (Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hi)
  ipra_zle [upper,lower] 𝔞 (Q*H)*sl (Common.mul_le_mul coeff h)

theorem bound_floor (p W J D y e k : PTm n) (L B : ZT n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] le one (count s.radix (pairT p (pairT J (packed W J D y e))) k)) :
    let x := pairT p (pairT J (packed W J D y e))
    Γ ⊢[PRAAx] rationalLE (ratio one (bottom J B * bottom J L))
      ((s.withRates rates).bound (top J L) (bottom J L) x k (top J B) (bottom J B)) := by
  intro x
  have a := (TerminalRateCeiling.paid J L hJ).andE₁
  have b := (TerminalRateCeiling.paid J B hJ).andE₁
  refine (s.withRates rates).bound_of_products _ _ x k _ _ a.andE₁ a.andE₂ b.andE₁ b.andE₂ hc
    (prod_one_le_bounded _ _ _ ?_) (prod_le_bounded _ _ _ _ _ ?_)
  · ipra_enter [_hj] with [hJ] using [x,TerminalLiftPayload.subst_packed]
    exact (s.quoted rates _ _ _ _ hJ).andE₁.andE₂
  · ipra_enter [_hj] with [hJ] using [x,TerminalLiftPayload.subst_packed]
    exact s.quote_floor _ _ _ _ _ _ _ hJ

#print axioms quote_floor
#print axioms bound_of_products
#print axioms bound_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
