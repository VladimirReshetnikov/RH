import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainLossCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLossCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossFiniteSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossMultiplier
import IPRADerivations.Core.BinderTactics

/-! The original ordinary local loss is allocated to its actual
harmonic slot in the finite four-column table. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossAllocation

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Common (one_le_two)
open TerminalOriginalPrimeLoss (liftMultiplier numerator smallNonsplit)
open TerminalOriginalPrimeLossCharge (ordinary_charge unitCharge)
open TerminalPrimeLossFiniteSum (allocation row_at_hit)
open TerminalPrimeLossSlots (code data route target weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def available (m P N T p : PTm n) :=
  inst2 (oB (allocation target weight)) p (pairT (N*num 4) (data m P T (fact N)))

private theorem at_route (m P N T p c r A : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hN : Γ ⊢[PRAAx] le c N) (hr : Γ ⊢[PRAAx] lt r (num 4))
    (hit : Γ ⊢[PRAAx] route m P c r ≐ p)
    (bound : Γ ⊢[PRAAx] le A (T*quo (fact N) c)) :
    Γ ⊢[PRAAx] le A (available m P N T p) :=
  row_at_hit target weight p (code c r) (N*num 4) (data m P T (fact N)) A
    (TerminalPrimeLossSlots.code_bound c r N hc hN hr)
    ((TerminalPrimeLossSlots.target_at m P T (fact N) c r hc hr).eqTrans hit)
    (le_congr (.eqRefl _) (TerminalPrimeLossSlots.weight_at m P T (fact N) c r hc hr).eqSymm bound)

/-- Each original small nonsplit prime is paid by an actual slot of
the same harmonic table. A congruence uses the corresponding paid
quotient. Other primes use their own index. -/
theorem ordinary_allocation (d p N P m f a b L F W V : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le p N)
    (chosen : Γ ⊢[PRAAx] smallNonsplit d p N ≐ one)
    (logBound : Γ ⊢[PRAAx] le W V) :
    Γ ⊢[PRAAx] le (numerator d p N P m f a b L F*W) (available m P N (unitCharge f a L V) p) := by
  refine .orE (eq_or_ne (rem (pred p) m) zero) ?_ ?_
  · ipra_branch minus with [hm,hp,hN,chosen,logBound]
    let c := quo (pred p) m
    have place := TerminalGainLossCoordinates.minus_one m p hm hp minus
    have hRoute := le_congr (congrMul (TerminalPrimeLossMultiplier.minus m p minus).eqSymm (.eqRefl c))
      (.eqRefl _) place.andE₂.andE₂.andE₂
    have charge := ordinary_charge d p N P m f a b L F W V c (le_trans one_le_two hp) hN
      place.andE₁ (le_trans place.andE₂.andE₁ hN) chosen logBound hRoute
    exact at_route m P N _ p c (num 3) _ place.andE₁ (le_trans place.andE₂.andE₁ hN)
      (by ipra_le!) ((TerminalPrimeLossSlots.route_above m P c).eqTrans place.andE₂.andE₂.andE₁) charge
  · ipra_branch notMinus with [hm,hp,hN,chosen,logBound]
    refine .orE (eq_or_ne (rem (succ p) m) zero) ?_ ?_
    · ipra_branch plus with [hm,hp,hN,chosen,logBound]
      let c := quo (succ p) m
      have place := TerminalGainLossCoordinates.plus_one m p hm (le_trans one_le_two hp) plus
      have hRoute := le_congr (congrMul (TerminalPrimeLossMultiplier.plus m p plus).eqSymm (.eqRefl c))
        (.eqRefl _) place.andE₂.andE₂.andE₂
      have charge := ordinary_charge d p N P m f a b L F W V c (le_trans one_le_two hp) hN
        place.andE₁ (le_trans place.andE₂.andE₁ hN) chosen logBound hRoute
      have address := (congrPred place.andE₂.andE₂.andE₁).eqTrans (pred_succ p)
      exact at_route m P N _ p c one _ place.andE₁ (le_trans place.andE₂.andE₁ hN)
        (by ipra_le!) ((TerminalPrimeLossSlots.route_below m P c).eqTrans address) charge
    · ipra_branch notPlus with [notMinus,hp,hN,chosen,logBound]
      have mult := TerminalPrimeLossMultiplier.other m p notMinus notPlus
      have hRoute := le_congr (congrMul mult.eqSymm (.eqRefl p)) (.eqRefl _)
        (mul_le_mul_right p one_le_two)
      have positive := le_trans one_le_two hp
      have charge := ordinary_charge d p N P m f a b L F W V p positive hN positive hN chosen logBound hRoute
      exact at_route m P N _ p p two _ positive hN (by ipra_le!) (TerminalPrimeLossSlots.route_regular m P p) charge

/-- The exceptional prime uses the first slot, with reciprocal index one. -/
theorem level_allocation (d N P m f a b L F W T : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (other : Γ ⊢[PRAAx] smallNonsplit d P N ≐ zero)
    (paid : Γ ⊢[PRAAx] le (TerminalOriginalPrimeLoss.level N m f b F*W) (T*fact N)) :
    Γ ⊢[PRAAx] le (numerator d P N P m f a b L F*W) (available m P N T P) := by
  have q : Γ ⊢[PRAAx] quo (fact N) one ≐ fact N :=
    Division.quo_eq_mul (LeanProofs.IPRA.Common.succ_pos zero) (one_mul (fact N)).eqSymm
  exact at_route m P N T P one zero _ (le_refl one) hN (by ipra_le!)
    (TerminalPrimeLossSlots.route_level m P one)
    (le_congr (congrMul (TerminalOriginalPrimeLoss.level_at d N P m f a b L F other).eqSymm (.eqRefl W))
      (congrMul (.eqRefl T) q.eqSymm) paid)

#print axioms ordinary_allocation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossAllocation
