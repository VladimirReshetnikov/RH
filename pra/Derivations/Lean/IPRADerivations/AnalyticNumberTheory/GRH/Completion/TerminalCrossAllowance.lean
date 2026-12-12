import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossFinite

/-! Saturate one cohort's common exponent after paying for the other.
The available ceiling uses the actual rounded gains. In particular it
does not depend on the completion table or its solver clock. The dual
choice also covers rank zero when there are auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open TerminalCompletionExponential (completionExponent)
open TerminalGainCeiling (floor_maximal)
open TerminalGainRounding (floor floor_bounds)

namespace TerminalCrossAllowance

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (r u : PTm n) (v e : ZT n) :=
  floor (v-ZT.ofNat u*e) r

theorem fits (r u : PTm n) (v e : ZT n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] zle (ZT.ofNat r*cap r u v e+ZT.ofNat u*e) v := by
  have h := (floor_bounds (v-ZT.ofNat u*e) r hr).andE₁
  unfold cap
  ipra_zle zsl h

theorem greatest (r u : PTm n) (v e a : ZT n) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat r*a+ZT.ofNat u*e) v) : Γ ⊢[PRAAx] zle a (cap r u v e) := by
  apply floor_maximal _ _ _ hr
  ipra_zle zsl h

theorem empty (a e : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (completionExponent zero zero a e) (ZT.ofNat zero) := by
  apply ZT.derive
  simp only [completionExponent,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,natEq (monus_zero (Γ := Γ) zero),
    Q.mk_zero,map_zero]
  ring

#print axioms empty
#print axioms fits
#print axioms greatest

end TerminalCrossAllowance

namespace TerminalCrossCertificate.Model

open TerminalCrossAllowance (cap fits greatest)

variable {Γ : List (Fm PTm 1)} (w : Model)

def fullPrice (s : Witness) (r : PTm 1) (b : ZT 1) : Sample :=
  { w.sample s with a := cap r (monus w.k r) (w.norm.ceiling r b).exponent s.e }

def auxiliaryPrice (s : Witness) (r : PTm 1) (b : ZT 1) : Sample :=
  { w.sample s with e := cap (monus w.k r) r (w.norm.ceiling r b).exponent s.a }

theorem at_price (s : Witness) (r : PTm 1) (b : ZT 1) (hr : Γ ⊢[PRAAx] le one r)
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (tests : Γ ⊢[PRAAx] w.tests s)
    (obs : Γ ⊢[PRAAx] w.observations (w.fullPrice s r b) r b) :
    Γ ⊢[PRAAx] (w.norm.ceiling r b).nonzero ⋏ (w.norm.ceiling r b).determinant :=
  w.estimates (w.fullPrice s r b) r b guards (w.identities s guards.andE₁ tests) obs
    (fits r (monus w.k r) _ s.e hr)

private theorem swapped {n : ℕ} {Δ : List (Fm PTm n)} (r u : PTm n) (v a : ZT n)
    (hu : Δ ⊢[PRAAx] le one u) :
    Δ ⊢[PRAAx] zle (ZT.ofNat r*a+ZT.ofNat u*cap u r v a) v := by
  have h := fits u r v a hu
  ipra_zle zsl h

theorem at_auxiliary_price (s : Witness) (r : PTm 1) (b : ZT 1)
    (hu : Γ ⊢[PRAAx] le one (monus w.k r))
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (tests : Γ ⊢[PRAAx] w.tests s)
    (obs : Γ ⊢[PRAAx] w.observations (w.auxiliaryPrice s r b) r b) :
    Γ ⊢[PRAAx] (w.norm.ceiling r b).nonzero ⋏ (w.norm.ceiling r b).determinant :=
  w.estimates (w.auxiliaryPrice s r b) r b guards (w.identities s guards.andE₁ tests) obs
    (swapped r (monus w.k r) _ s.a hu)

#print axioms at_price
#print axioms at_auxiliary_price

end TerminalCrossCertificate.Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
