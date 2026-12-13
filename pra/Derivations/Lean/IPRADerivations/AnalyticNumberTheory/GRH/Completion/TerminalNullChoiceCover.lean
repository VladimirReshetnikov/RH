import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceTotal

/-! A pair of rows of insufficient combined weight forces an actual
form test (or a whole block of coordinate tests) above its row weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def allEntries (U h X : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift h) ⟶ lt (Syn.shift X) (entry (Syn.shift U) (succ (var 0))))

def forced (U V h h' X Y : PTm k) : Fm PTm k :=
  (lt Y (entry V zero) ⋏ h ≐ one) ⋎ allEntries V h' Y ⋎
  (lt X (entry U zero) ⋏ h' ≐ one) ⋎ allEntries U h X

ipra_subst allEntries [Syn.subst_shift,Syn.shift_subst]
ipra_subst forced

theorem all_entries_at (U h X j : PTm k) (hu : Γ ⊢[PRAAx] allEntries U h X)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] lt X (entry U (succ j)) := by
  ipra_elim hu at j with [hj] using [allEntries]

private theorem high_pair (t x y h X : PTm k)
    (hx : Γ ⊢[PRAAx] x ≐ one) (ht : Γ ⊢[PRAAx] lt X t) :
    Γ ⊢[PRAAx] lt X (entry (prices t x y h) zero) := by
  ipra_rw [price_pair,hx,Common.mul_one_right]
  exact ht

private theorem high_entries (t x y h X : PTm k)
    (hy : Γ ⊢[PRAAx] y ≐ one) (ht : Γ ⊢[PRAAx] lt X t) :
    Γ ⊢[PRAAx] allEntries (prices t x y h) h X := by
  unfold allEntries
  ipra_enter [hi] with [hy,ht]
  ipra_rw [price_entry _ _ _ _ _ hi,hy,Common.mul_one_right]
  exact ht

/-- Convert the combinatorial cover to the strict tests used by the
pivot procedure, at arbitrary prices on the two sides. -/
theorem forced_of_cover (t t' a b M M' h h' X Y : PTm k)
    (c : Γ ⊢[PRAAx] covers a b M M' h h')
    (hx : Γ ⊢[PRAAx] lt X t) (hy : Γ ⊢[PRAAx] lt Y t') :
    Γ ⊢[PRAAx] forced (sourcePrices t a b M h) (partnerPrices t' a b M' h') h h' X Y := by
  unfold forced
  unfold covers at c
  ipra_rcases c as c₁ | c₂ | c₃ | c₄ with [hx,hy]
  · exact .orI₁ (.andI (high_pair _ _ _ _ _ c₁.andE₁ hy) c₁.andE₂)
  · exact .orI₂ (.orI₁ (high_entries _ _ _ _ _ c₂ hy))
  · exact .orI₂ (.orI₂ (.orI₁ (.andI (high_pair _ _ _ _ _ c₃.andE₁ hx) c₃.andE₂)))
  · exact .orI₂ (.orI₂ (.orI₂ (high_entries _ _ _ _ _ c₄ hx)))

/-- Below the combined threshold the actual chosen edge forces at
least one of the four vanishing tests. No positivity of p is required. -/
theorem forced_of_lt (p J e M M' K K' N h h' X Y : PTm k)
    (he : Γ ⊢[PRAAx] le e J) (ok : Γ ⊢[PRAAx] neg (exempt M M' h h'))
    (small : Γ ⊢[PRAAx] lt (pw p e * X + Y) (pw p J)) :
    let q := pw p e
    let a := oneAtSource q M M' K K' N
    let b := lowAtSource q K K' N
    Γ ⊢[PRAAx] forced (sourcePrices (pw p (monus J e)) a b M h)
      (partnerPrices (pw p J) a b M' h') h h' X Y := by
  intro q a b
  have sc : Γ ⊢[PRAAx] pw p J ≐ q * pw p (monus J e) :=
    (congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add p e _)
  have hx : Γ ⊢[PRAAx] lt X (pw p (monus J e)) :=
    Order.lt_of_mul_lt_mul_left (lt_congr (.eqRefl _) sc (lt_of_le_of_lt (le_add_right _ _) small))
  exact forced_of_cover _ _ a b M M' h h' X Y (covers_choice _ _ _ _ M M' h h' ok)
    hx (lt_of_le_of_lt (le_add_left _ _) small)

private theorem pay_exempt (q X Y C D T R : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le T R)
    (charge : Γ ⊢[PRAAx] neg (C ≐ zero) ⋎ neg (D ≐ zero)) :
    Γ ⊢[PRAAx] le T (q * (X + R * C) + (Y + R * D)) := by
  ipra_rcases charge as c | d with [hq,hr]
  · have h := mul_le_mul_left R (OrderTactics.one_le_of_ne_zero c)
    have m := mul_le_mul_right (R * C) hq
    ipra_le! with [h,m,hr]
  · have h := mul_le_mul_left R (OrderTactics.one_le_of_ne_zero d)
    ipra_le! with [h,hr]

/-- A charged pair pays the full threshold, or the weight comparison
forces the tests for vanishing. R prices one ordinary row charge, and
may exceed p^J when the prime is ramified. -/
theorem charged_or_forced (p J e M M' K K' N h h' X Y C D R : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le e J)
    (hr : Γ ⊢[PRAAx] le (pw p J) R)
    (charge : Γ ⊢[PRAAx] exempt M M' h h' ⟶ neg (C ≐ zero) ⋎ neg (D ≐ zero)) :
    let q := pw p e
    let a := oneAtSource q M M' K K' N
    let b := lowAtSource q K K' N
    Γ ⊢[PRAAx] le (pw p J) (q * (X + R * C) + (Y + R * D)) ⋎
      forced (sourcePrices (pw p (monus J e)) a b M h)
        (partnerPrices (pw p J) a b M' h') h h' X Y := by
  intro q a b
  ipra_by_cases ex : exempt M M' h h' with *
  · exact .orI₁ (pay_exempt q X Y C D _ R (pw_one_le hp e) hr (charge.impE ex))
  · ipra_rcases lt_or_le (q * X + Y) (pw p J) as small | big with [he,ex]
    · exact .orI₂ (forced_of_lt p J e M M' K K' N h h' X Y he ex small)
    · exact .orI₁ (le_trans big (by ipra_le!))

#print axioms charged_or_forced
#print axioms all_entries_at
#print axioms forced_of_cover
#print axioms forced_of_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
