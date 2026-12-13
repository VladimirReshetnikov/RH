import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceCover

/-! Local charges at conjugate places. M and M' test membership of the
respective primes in the marked set. I tests the row in their common
set of neighbor indices. Every test uses zero for absence. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

def marked (M : PTm k) := monus one (eqb M zero)
def neighborTerm (M I : PTm k) := marked M * marked I

def neighborCharge (M M' I h : PTm k) :=
  marked M * eqb h one * eqb I zero + neighborTerm M' I

def net (M I h : PTm k) := marked M * (eqb h one + low h * marked I)

ipra_subst marked
ipra_subst neighborTerm
ipra_subst neighborCharge
ipra_subst net

/-- The conjugate term cancels. A marked singleton pays one box and
a marked low column pays only for its selected indices. -/
theorem neighbor_net (M M' I h : PTm k) :
    Γ ⊢[PRAAx] neighborTerm M I + neighborCharge M M' I h ≐
      neighborTerm M' I + net M I h := by
  unfold neighborCharge net neighborTerm low marked
  ipra_by_cases e : I ≐ zero
  · ipra_rw [eqb_of_eq e,monus_self]
    ipra_ring
  · ipra_rw [eqb_of_ne e,monus_zero]
    ipra_by_cases f : h ≐ one
    · ipra_rw [eqb_of_eq f,monus_self]
      ipra_ring
    · ipra_rw [eqb_of_ne f,monus_zero]
      ipra_ring

private theorem charge_at_mark (M M' I h h' : PTm k)
    (hm : Γ ⊢[PRAAx] neg (M ≐ zero)) (hh : Γ ⊢[PRAAx] h ≐ one) :
    Γ ⊢[PRAAx] neg (neighborCharge M M' I h ≐ zero) ⋎
      neg (neighborCharge M' M I h' ≐ zero) := by
  unfold neighborCharge neighborTerm marked
  ipra_by_cases e : I ≐ zero with *
  · refine .orI₁ (OrderTactics.ne_zero_of_one_le ?_)
    ipra_rw [eqb_of_ne hm,eqb_of_eq hh,eqb_of_eq e,monus_zero,monus_self]
    ipra_le!
  · refine .orI₂ (OrderTactics.ne_zero_of_one_le ?_)
    ipra_rw [eqb_of_ne hm,eqb_of_ne e,monus_zero]
    ipra_le!

/-- The marked singleton and its conjugate cover every exempt pair
at their common row index, for either orientation of the edge. -/
theorem neighbor_covers (M M' I h h' : PTm k) :
    Γ ⊢[PRAAx] exempt M M' h h' ⟶
      neg (neighborCharge M M' I h ≐ zero) ⋎ neg (neighborCharge M' M I h' ≐ zero) := by
  unfold exempt
  ipra_enter [ex]
  ipra_rcases ex as ⟨hh,hm | ⟨hh',hm'⟩⟩
  · exact charge_at_mark M M' I h h' hm hh.wk
  · ipra_rcases charge_at_mark M' M I h' h hm' hh' as c | d
    · exact .orI₂ c
    · exact .orI₁ d

/-- With these concrete charges no exemption hypothesis remains. -/
theorem neighbor_or_forced (p J e M M' K K' N h h' X Y I R : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le e J)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) :
    let q := pw p e
    let a := oneAtSource q M M' K K' N
    let b := lowAtSource q K K' N
    Γ ⊢[PRAAx] le (pw p J) (q * (X + R * neighborCharge M M' I h) +
        (Y + R * neighborCharge M' M I h')) ⋎
      forced (sourcePrices (pw p (monus J e)) a b M h)
        (partnerPrices (pw p J) a b M' h') h h' X Y :=
  charged_or_forced p J e M M' K K' N h h' X Y _ _ R hp he hr (neighbor_covers M M' I h h')

#print axioms neighbor_net
#print axioms neighbor_covers
#print axioms neighbor_or_forced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
