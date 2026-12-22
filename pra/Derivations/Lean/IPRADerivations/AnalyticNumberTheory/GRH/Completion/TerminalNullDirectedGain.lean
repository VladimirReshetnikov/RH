import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicePrimeGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroColumnUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPartnerRoute

/-! # Clear the two readings of a directed edge

One label determines the full singleton order and the source
weight. The forward permutation gives the partner weight used
in the factorial gain. Keep both marking savings and excess
costs visible after clearing the powers in the directed fee. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.NaturalMinimum (removed subst_removed)
open PrimeRemainderPlaceWeights (subst_placeWeight)
open ReducedResidues (labels label forwardTable)
open TerminalLocalPrimeGain (multiplicity)
open TerminalNullChoice (excess subst_excess correction subst_correction siteGain site_gain_read)
open TerminalNullChoice.Stage (table table_gain level baseShift columnOffset boxOffset)
open TerminalOriginalPrimeGain (partner)
open TerminalOriginalPrimeGainSum (subst_selected)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def keptAt (M A s : PTm k) := entry A s * eqb (entry M s) zero
def saving (u M A W s t : PTm k) := removed (entry A s) (keptAt M A s) (u*entry W t)
def surcharge (u M A W m B H s t : PTm k) :=
  correction u (keptAt M A s) (keptAt M A t) (entry W s) (entry W t) m B H
def siteHeight (A W m B H s : PTm k) :=
  entry A s + (m*entry W s+H) + (entry W s+B)

ipra_subst keptAt [subst_entry]
ipra_subst [saving,surcharge,siteHeight] [subst_entry,subst_keptAt,subst_removed,subst_correction]

theorem routed_gain_read (d p e q D places x N b m s t : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (ht : Γ ⊢[PRAAx] lt t (phi D))
    (route : Γ ⊢[PRAAx] label D t ≐ partner D p e (label D s)) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    Γ ⊢[PRAAx] pw p e*siteGain d p e q D places x N b m (label D s) ≐
      multiplicity d p e*fact N*excess (pw p e) (entry A s) (entry W s) (entry W t) m := by
  intro A W
  have reads := actual_weights (Γ := Γ) D q places x N b
  have src : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b s := by
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  have dst : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b t := by
    ipra_elim reads at t with [ht] using [weightRows,subst_weightAt]
  unfold label at route
  ipra_rw [src.andE₁,src.andE₂,dst.andE₂,route] using [subst_excess,subst_selected,subst_placeWeight]
  exact site_gain_read d p e q D places x N b m (label D s) hp hD hx hN hb div

/-- The scale relation is uniform on the positive edges of each
prime type. In particular, this lemma does not charge a gain on
the exceptional ramified edge of exponent zero. -/
theorem directed_balance (d p J q D places x N b m h j g M E r den I s a : PTm k)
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
    Γ ⊢[PRAAx] den*pw p J*siteGain d p e q D places x N b m (label D s) +
        two*I*fact N*(directedCost p J M K R E (level m h j) s a + v*saving (pw p e) M A W s t) ≐
      two*I*fact N*v*(siteHeight A W m B H s + surcharge (pw p e) M A W m B H s t) := by
  intro A W K R e t v B H
  have matchSite := forward_partner p D E r a s hD cop ha hs
  have read := routed_gain_read d p e q D places x N b m s t hp hD hx hN hb div hs
    matchSite.andE₁ matchSite.andE₂
  have cols := table_gain (pw p e) M A W m h j g _ s t (pw_one_le hp e) hm hh room hs matchSite.andE₁
  have split := (congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add p e (monus J e))
  dsimp only [directedCost,saving,keptAt,siteHeight,surcharge,K,B,H]
  ipra_lc [e,v,t,R] 𝔞 (den*siteGain d p e q D places x N b m (label D s))*natEq split +
    𝔞 (den*v)*natEq read +
    𝔞 (v*fact N*excess (pw p e) (entry A s) (entry W s) (entry W t) m)*natEq price +
    𝔞 (two*I*fact N*v)*natEq cols

#print axioms routed_gain_read
#print axioms directed_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
