import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceArithmetic

/-! The class-one sum consists of the far-weight contribution
at every place, with a nonnegative correction at selected partners. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceCorrection

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderPlaceWeights (offWeight placeWeight split_weight_bounds)
open TerminalOriginalPrimeGain (selected partnerAt)
open TerminalGainPlaceArithmetic (denseTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clipped (d j Y W H : PTm n) :=
  (monus one (inst2 quadP j d)+inst2 quadM j d)*monus (quo H j*Y) (H*W)

def farValue (d j x N b : PTm n) := clipped d j (x*b) (offWeight x N b) (fact N)

def nearValue (d j x N b : PTm n) := clipped d j (x*b) b (fact N)

def correction (d j x N b : PTm n) := monus (farValue d j x N b) (nearValue d j x N b)

theorem near_le_far (d j Q x N b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    Γ ⊢[PRAAx] le (nearValue d j x N b) (farValue d j x N b) := by
  let a := quo (fact N) j*(x*b)
  let W := offWeight x N b
  let H := fact N
  have upper := (split_weight_bounds Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂.andE₁
  have paid := le_trans (Common.le_add_monus a (H*W)) (add_le_add_right (monus a (H*W)) (mul_le_mul_left H upper))
  exact mul_le_mul_left _ (Order.monus_le_of_le_add paid)

/-- At a selected partner, add the exact near-to-far difference
back to the original class-one row. Every other partner already
contributes its full far value. -/
theorem row_balance (d j Q places x N b τ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let member := selected places (partnerAt Q j τ)
    Γ ⊢[PRAAx] denseTerm d Q places x N b (x*b) τ j+member*correction d j x N b ≐ farValue d j x N b := by
  intro member
  have bound := near_le_far d j Q x N b hQ hx hN hb div
  have cases : Γ ⊢[PRAAx] member ≐ zero ⋎ member ≐ one := Common.sg_zero_or_one _
  refine .orE cases ?_ ?_
  · ipra_branch absent
    have weight : (member ≐ zero)::Γ ⊢[PRAAx] placeWeight member x N b ≐ offWeight x N b := by
      have bit := (Common.congrEqb absent (.eqRefl one)).eqTrans (eqb_zero_of_lt (le_refl one))
      dsimp only [placeWeight]
      ipra_rw [bit,monus_zero]
      ipra_ring
    change _ ⊢[PRAAx] clipped d j (x*b) (placeWeight member x N b) (fact N)+
      member*correction d j x N b ≐ farValue d j x N b
    dsimp only [clipped,farValue]
    ipra_rw [weight,absent]
    ipra_ring
  · ipra_branch marked with [bound]
    have weight : (member ≐ one)::Γ ⊢[PRAAx] placeWeight member x N b ≐ b := by
      dsimp only [placeWeight]
      ipra_rw [eqb_of_eq marked,monus_self]
      ipra_ring
    have actual : (member ≐ one)::Γ ⊢[PRAAx]
        denseTerm d Q places x N b (x*b) τ j ≐ nearValue d j x N b := by
      change _ ⊢[PRAAx] clipped d j (x*b) (placeWeight member x N b) (fact N) ≐ nearValue d j x N b
      dsimp only [clipped,nearValue]
      ipra_rw [weight]
    exact (congrAdd actual ((congrMul marked (.eqRefl _)).eqTrans (one_mul _))).eqTrans
      (eq_add_of_le bound).eqSymm

#print axioms row_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceCorrection
