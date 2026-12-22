import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedGain

/-! # Factorial credits for the saving and surcharge on one edge

The surcharge vanishes past the far cutoff. The saving can remain
positive there, so only its integer quotient is credited. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open PrimeRemainderPlaceWeights (weight_cap place_weight_bounds)
open ReducedResidues (label forwardTable)
open TerminalLocalPrimeGain (multiplicity)
open TerminalNullChoice (siteGain covered_edge)
open TerminalNullChoice.Stage (table level baseShift columnOffset boxOffset)
open TerminalOriginalPrimeGainSum (subst_multiplicity)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def credit (d p e N Y : PTm k) :=
  multiplicity d p e*quo (fact N) (pw p e)*Y

ipra_subst credit [subst_multiplicity,fact,pw,quo,subst_ap2]

/-- Any two sites in the table suffice, even before specifying the route. -/
theorem surcharge_zero {D q places x N b A W L Q s t : PTm k} (u M m B H : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (reads : Γ ⊢[PRAAx] weightRows A W L q places x N b Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (ht : Γ ⊢[PRAAx] lt t Q) :
    Γ ⊢[PRAAx] le N u ⟶ surcharge u M A W m B H s t ≐ zero := by
  have src : Γ ⊢[PRAAx] weightAt A W L q places x N b s := by
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  have dst : Γ ⊢[PRAAx] weightAt A W L q places x N b t := by
    ipra_elim reads at t with [ht] using [weightRows,subst_weightAt]
  have kept : Γ ⊢[PRAAx] le (keptAt M A s) (entry A s) :=
    le_congr (.eqRefl _) (Common.mul_one_right _) (mul_le_mul_left _ (Common.eqb_le_one _ _))
  have long : Γ ⊢[PRAAx] le (entry A s) (x*b) :=
    le_congr src.andE₁.eqSymm (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _))
  have small := (place_weight_bounds (TerminalOriginalPrimeGain.selected places (entry L s)) D x N b
    hD hx hN hb div).andE₂.andE₂.andE₁
  have short := le_trans (le_congr src.andE₂.eqSymm (.eqRefl _) small)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right b hx))
  have cover := le_congr (.eqRefl _) (congrMul (.eqRefl N) dst.andE₂.eqSymm)
    (weight_cap (TerminalOriginalPrimeGain.selected places (entry L t)) D x N b (x*b) hD hx hN hb div (le_refl _))
  ipra_enter [hu] with [kept,long,short,cover]
  have cap := le_trans cover (mul_le_mul_right _ hu)
  exact (covered_edge u _ _ (keptAt M A t) _ _ m B H kept
    (le_trans long cap) (le_trans short cap)).andE₂

theorem directed_inequality (d p J q D places x N b m h j g M E r den I s a : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hm : Γ ⊢[PRAAx] lt one m)
    (hh : Γ ⊢[PRAAx] le one h) (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (ha : Γ ⊢[PRAAx] lt a r)
    (he : Γ ⊢[PRAAx] le (entry E a) J)
    (price : Γ ⊢[PRAAx] den*multiplicity d p (entry E a) ≐ two*I) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let K := table A W m h j g (phi D)
    let R := forwardTable p D E r
    let e := entry E a
    let t := entry (entry R a) s
    let v := pw p (monus J e)
    let B := columnOffset m h j g
    let H := boxOffset m h j g
    Γ ⊢[PRAAx] le
      (den*pw p J*(siteGain d p e q D places x N b m (label D s) +
          credit d p e N (saving (pw p e) M A W s t)) +
        two*I*fact N*directedCost p J M K R E (level m h j) s a)
      (two*I*fact N*v*siteHeight A W m B H s +
        den*pw p J*credit d p e N (surcharge (pw p e) M A W m B H s t)) := by
  intro A W K R e t v B H
  have balance := directed_balance d p J q D places x N b m h j g M E r den I s a
    hp hD hx hN hb div cop hm hh room hs ha he price
  have split := (congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add p e (monus J e))
  have scale : Γ ⊢[PRAAx] den*pw p J*multiplicity d p e ≐ two*I*v*pw p e := by
    ipra_lc [e,v] 𝔞 (den*multiplicity d p e)*natEq split + 𝔞 (v*pw p e)*natEq price
  have ht := (forward_partner p D E r a s hD cop ha hs).andE₁
  exact Primes.factorial_weighted_balance (pw_one_le hp e) scale balance
    (surcharge_zero (pw p e) M m B H hD hx hN hb div (actual_weights D q places x N b) hs ht)

#print axioms subst_credit
#print axioms surcharge_zero
#print axioms directed_inequality

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
