import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWeights

/-! A block of h+1 prices for the weighted change of basis. Index zero
is the pairing and each successor is a coordinate form. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open TerminalNullFrame (weight weight_succ)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def priceBody : PTm 2 :=
  let z := var 1
  let u := eqb (var 0) zero
  fstT z * (u * fstT (sndT z) + monus one u * sndT (sndT z))

def prices (t x y h : PTm k) := sequence priceBody (succ h) (pairT t (pairT x y))
ipra_subst prices

theorem price_at (t x y h j : PTm k) (hj : Γ ⊢[PRAAx] lt j (succ h)) :
    Γ ⊢[PRAAx] entry (prices t x y h) j ≐
      t * (eqb j zero * x + monus one (eqb j zero) * y) := by
  refine (sequence_decode priceBody hj).eqTrans ?_
  ipra_eval [priceBody]

theorem price_pair (t x y h : PTm k) :
    Γ ⊢[PRAAx] entry (prices t x y h) zero ≐ t * x := by
  refine (price_at t x y h zero (Common.one_le_succ h)).eqTrans ?_
  ipra_rw [eqb_of_eq (.eqRefl zero),monus_self]
  ipra_ring

theorem price_entry (t x y h i : PTm k) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (prices t x y h) (succ i) ≐ t * y := by
  refine (price_at t x y h (succ i) (Order.succ_le_succ hi)).eqTrans ?_
  ipra_rw [eqb_zero_of_gt (Common.one_le_succ i),monus_zero]
  ipra_ring

private theorem price_prefix (t x y h m : PTm k) (hm : Γ ⊢[PRAAx] le m h) :
    Γ ⊢[PRAAx] weight (prices t x y h) (succ m) ≐ t * (x + m * y) := by
  ipra_induct_upto m
  · ipra_rw [weight_succ,price_pair]
    unfold weight
    ipra_rw [sum_zero]
    ipra_ring
  · ipra_step [ih,hi] with [hm]
    ipra_scope i sh Δ shifting [t,x,y,h]
    ipra_rw [weight_succ,ih,price_entry t' x' y' h' i (lt_of_lt_of_le hi hm)]
    dsimp only [t',x',y',h',i,Syn.shift]
    ipra_ring

/-- Total price of the block passed to the weighted pivot loop. -/
theorem price_weight (t x y h : PTm k) :
    Γ ⊢[PRAAx] weight (prices t x y h) (succ h) ≐ t * (x + h * y) :=
  price_prefix t x y h h (le_refl _)

def sourcePrices (t a b M h : PTm k) :=
  prices t (sourcePair h) (sourceEntry a b M h) h

def partnerPrices (t a b M h : PTm k) :=
  prices t (partnerPair a M h) (partnerEntry b h) h

ipra_subst sourcePrices
ipra_subst partnerPrices

theorem source_weight (t a b M h : PTm k) :
    Γ ⊢[PRAAx] weight (sourcePrices t a b M h) (succ h) ≐ t * sourceCount a b M h :=
  price_weight _ _ _ _

theorem partner_weight (t a b M h : PTm k) :
    Γ ⊢[PRAAx] weight (partnerPrices t a b M h) (succ h) ≐ t * partnerCount a b M h :=
  price_weight _ _ _ _

#print axioms price_at
#print axioms price_pair
#print axioms price_entry
#print axioms price_weight
#print axioms source_weight
#print axioms partner_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
