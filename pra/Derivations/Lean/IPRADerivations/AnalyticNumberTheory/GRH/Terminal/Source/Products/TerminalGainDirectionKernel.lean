import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceCorrection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda
import IPRADerivations.Core.Fubini

/-! The original direction uses the selected weight at its own place
and the weight at the reflected partner in the reciprocal term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainDirectionKernel

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam lamB)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lam_zero)
open TerminalOriginalPrimeGain (selected partnerAt)
open TerminalGainPlaceArithmetic (denseTerm)
open TerminalGainPlaceCorrection (clipped)
open PrimeRemainderPlaceWeights (placeWeight offWeight split_weight_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weight_unselected (a x N b : PTm n) (off : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] placeWeight a x N b ≐ offWeight x N b := by
  have bit := (Common.congrEqb off (.eqRefl one)).eqTrans (eqb_zero_of_lt (le_refl one))
  dsimp only [placeWeight]
  ipra_rw [bit,monus_zero]
  ipra_ring

private theorem weight_selected (a x N b : PTm n) (on : Γ ⊢[PRAAx] a ≐ one) :
    Γ ⊢[PRAAx] placeWeight a x N b ≐ b := by
  dsimp only [placeWeight]
  ipra_rw [eqb_of_eq on,monus_self]
  ipra_ring

private theorem clipped_zero (d j Y W H : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hW : Γ ⊢[PRAAx] le Y W) :
    Γ ⊢[PRAAx] clipped d j Y W H ≐ zero := by
  have q := Division.quo_le_self (x := H) (Common.pos_of_one_le hj)
  have cap := Common.mul_le_mul q hW
  exact mul_eq_zero_of_right cap

/-- Only a selected source place with an unselected reflected
partner can contribute a positive direction gain. -/
theorem direction_at (d j Q places x N b τ : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let source := selected places τ
    let partner := selected places (partnerAt Q j τ)
    let F := offWeight x N b
    Γ ⊢[PRAAx] denseTerm d Q places x N b (placeWeight source x N b) τ j ≐
      source*monus one partner*clipped d j b F (fact N) := by
  intro source partner F
  let partnerWeight := placeWeight partner x N b
  have splitter := split_weight_bounds Q x N b hQ hx hN hb div
  have belowBase := splitter.andE₂.andE₂.andE₂.andE₁
  have casesPartner : Γ ⊢[PRAAx] partner ≐ zero ⋎ partner ≐ one := Common.sg_zero_or_one _
  have low : Γ ⊢[PRAAx] le F partnerWeight := .orE casesPartner
    (by
      ipra_branch off
      exact le_congr (.eqRefl _) (weight_unselected partner x N b off).eqSymm (le_refl F))
    (by
      ipra_branch on with [belowBase]
      exact le_congr (.eqRefl _) (weight_selected partner x N b on).eqSymm belowBase)
  change Γ ⊢[PRAAx] clipped d j (placeWeight source x N b) partnerWeight (fact N) ≐ _
  have cases : Γ ⊢[PRAAx] source ≐ zero ⋎ source ≐ one := Common.sg_zero_or_one _
  refine .orE cases ?_ ?_
  · ipra_branch off with [hj,low]
    have atSource := weight_unselected source x N b off
    have zero := clipped_zero d j (placeWeight source x N b) partnerWeight (fact N) hj
      (le_congr atSource.eqSymm (.eqRefl _) low)
    exact zero.eqTrans (mul_eq_zero_of_left (mul_eq_zero_of_left off)).eqSymm
  · ipra_branch on with [hj,casesPartner]
    have atSource := weight_selected source x N b on
    refine .orE casesPartner ?_ ?_
    · ipra_branch off with [atSource,on]
      have atPartner := weight_unselected partner x N b off
      dsimp only [partnerWeight]
      ipra_rw [atSource,atPartner,on,off,monus_zero]
      ipra_ring
    · ipra_branch marked with [atSource,hj]
      have atPartner := weight_selected partner x N b marked
      have cap := le_congr atSource.eqSymm atPartner.eqSymm (le_refl b)
      exact (clipped_zero d j _ _ _ hj cap).eqTrans
        (mul_eq_zero_of_left (mul_eq_zero_of_right ((congrMonus (.eqRefl one) marked).eqTrans (monus_self one)))).eqSymm

/-- The weighted identity also includes the zero address because
the literal Mangoldt row vanishes there. -/
theorem weighted (h : PTm 2) (d j Q places x N b τ z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let source := selected places τ
    let partner := selected places (partnerAt Q j τ)
    let F := offWeight x N b
    Γ ⊢[PRAAx] denseTerm d Q places x N b (placeWeight source x N b) τ j*Lam h j z ≐
      source*monus one partner*clipped d j b F (fact N)*Lam h j z := by
  intro source partner F
  refine .orE (zero_or_succ j) ?_ ?_
  · ipra_branch atZero
    have read := congrAp2 (sumF (lamB h)) (congrSucc atZero) (congrPairT atZero (.eqRefl z))
    have vanishes := read.eqTrans (lam_zero h z)
    ipra_rw [vanishes]
    ipra_ring
  · ipra_branch positive with [hQ,hx,hN,hb,div]
    exact congrMul (direction_at d j Q places x N b τ (Common.one_le_of_pos positive) hQ hx hN hb div) (.eqRefl _)

#print axioms direction_at
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainDirectionKernel
