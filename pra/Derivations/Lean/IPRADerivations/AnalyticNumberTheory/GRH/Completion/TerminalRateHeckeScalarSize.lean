import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

/-! # Cost of the ramified pairs in the chain and auxiliary scalars

There are at most m² pairs, each with at most 5r ratios. The far
cutoff bounds each inverse ratio. Even after squaring, half the
weight base remains available for rounding and price transfers. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairs (m r : PTm n) := m*m*(num 5*r)

private theorem count (x m r N b : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le (pw N (num 11)) b) :
    Γ ⊢[PRAAx] le (num 4*pairs m r*N) b := by
  have c : Γ ⊢[PRAAx] le (num 240) (pw x (num 4)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 240) (num 256) by ipra_le!)
      (le_congr (pw_numeral 4 4) (.eqRefl _) (pw_le_pw (num 4) hx))
  have e : Γ ⊢[PRAAx] le (num 4*pairs m r) (pw x (num 10)) := by
    have d := mul_le_mul_left (num 4) (Common.mul_le_mul hm (mul_le_mul_left (num 5) hr))
    unfold pairs
    refine le_trans d (le_congr ?_ ?_ (mul_le_mul_right (x*pw x (num 5)) c))
    · ipra_ring
    · ipra_pow_eq
  exact le_trans (le_congr (.eqRefl _) (by ipra_pow_eq)
    (mul_le_mul_right N (le_trans e (pw_le_pw (num 10) hN)))) hb

theorem scalar_size {Λ : List (Fm PTm 1)} (s : Inputs) (x t B p : PTm 1)
    (srcF : Λ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Λ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Λ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Λ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    Λ ⊢[PRAAx] le (num 4*pairs o.lifts (auxiliaryRank x)*o.far) o.base := by
  intro o
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx,hr,hm,_⟩
  let W := (atNear s x t).geometry.scale
  have floor : Λ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have sep := selected_scale_separation s x t (length o.places) (totalPlaceCount x) W B
    srcF srcG floor ratio.andE₁ (le_refl W) ratio.andE₂ hB
  have hN : Λ ⊢[PRAAx] le x o.far :=
    le_trans (le_base_pw (Common.one_le_succ (num 999999))) sep.andE₂.andE₁
  exact count _ _ _ _ _ hx hr hm hN
    (le_trans (pw_le_pw_exp (le_trans sep.andE₁ hN) (by ipra_le!)) sep.andE₂.andE₂.andE₁)

#print axioms scalar_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
