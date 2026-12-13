import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMultiplier

/-! Certify a signed scalar price from any positive rational radius. In particular a radius of 4⁻ʲ earns j whole units on the archimedean side. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open TerminalGeneratorMultiplier (caps)
open TerminalRateBudget (scale scale_positive raw refinement)
open TerminalRateCeiling (top bottom paid fits under)
open TerminalRateProduct (change_scale)

variable {Γ : List (Fm PTm 1)}

theorem caps_mono (P m A B U V : PTm 1)
    (hb : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] le (A*V) (U*B)) (e : Γ ⊢[PRAAx] caps P m A B) :
    Γ ⊢[PRAAx] caps P m U V := by
  unfold caps
  ipra_enter [hi] with [hb,hv,h]
  exact bounded_radius_mono _ _ _ _ _ hb hv h (e.allOpen.wk.impE hi)

/-- Compare the rational radius directly with the ceiling used on the final grid. -/
def accepts (A B D k : PTm 1) (a : ZT 1) :=
  le (A*bottom (scale D k) (raw k a)) (top (scale D k) (raw k a)*B)

theorem accepts_of_log (A B D k : PTm 1) (a : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] accepts A B D k a := by
  have hj := TerminalRateBudget.scale_positive D k hd
  have cost : Γ ⊢[PRAAx] under A B (scale D k) (raw k a) := by
    refine change_scale hd hj h ?_
    unfold scale raw
    apply ZT.derive
    ipra_simps
    ring
  exact fits _ _ _ _ hj cost

theorem accepts_mono (A B X Y D k : PTm 1) (a : ZT 1)
    (hy : Γ ⊢[PRAAx] le one Y) (e : Γ ⊢[PRAAx] le (A*Y) (X*B))
    (h : Γ ⊢[PRAAx] accepts X Y D k a) :
    Γ ⊢[PRAAx] accepts A B D k a := by
  unfold accepts at h ⊢
  apply Common.mul_cancel_le hy
  ipra_le 𝔞 (bottom (scale D k) (raw k a))*sl e + 𝔞 B*sl h

theorem caps_of_radius (P m A B D k : PTm 1) (a : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] accepts A B D k a) (e : Γ ⊢[PRAAx] caps P m A B) :
    Γ ⊢[PRAAx] caps P m (top (scale D k) (raw k a)) (bottom (scale D k) (raw k a)) :=
  caps_mono _ _ _ _ _ _ hb (paid _ _ (scale_positive D k hd)).andE₁.andE₂ h e

theorem caps_of_log (P m A B D k : PTm 1) (a : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] under A B D a)
    (e : Γ ⊢[PRAAx] caps P m A B) :
    Γ ⊢[PRAAx] caps P m (top (scale D k) (raw k a)) (bottom (scale D k) (raw k a)) := by
  exact caps_of_radius P m A B D k a hd h.andE₁.andE₂ (accepts_of_log _ _ _ _ _ hd h) e

theorem caps_of_decay (P m D k j : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] caps P m one (pw (num 4) j)) :
    let a := -ZT.ofNat (D*j)
    Γ ⊢[PRAAx] caps P m (top (scale D k) (raw k a)) (bottom (scale D k) (raw k a)) := by
  intro a
  have h := reciprocal_power D j hd
  refine caps_of_log _ _ _ _ _ _ _ hd h
    (caps_mono _ _ _ _ _ _ (pw_one_le (by ipra_le!) _) h.andE₁.andE₂ ?_ e)
  have four : Γ ⊢[PRAAx] pw (one+one) two ≐ num 4 := by
    ipra_rw [pw_succ (one+one) one,pw_one]
    ipra_ring
  ipra_rw [pw_base_one,← pw_pow (one+one) two j,four]
  exact le_refl _

#print axioms caps_mono
#print axioms accepts_of_log
#print axioms accepts_mono
#print axioms caps_of_radius
#print axioms caps_of_log
#print axioms caps_of_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
