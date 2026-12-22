import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleMultiple
import IPRADerivations.AnalyticNumberTheory.Riemann.BinaryLogarithmSquare

/-! # The slot cost and the common denominator of the marked transfer

The rank already bounds (j+1)(h−1). Consequently, after removing the
outer factor Q, the denominator loss is bounded by N³. The base window
bounds the digit count by N⁸, so a base of size N¹³ suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open BinaryLogarithm (square_lt_of_window)
open PrimeRemainderAdmissibleMultiple (weightBase weight_base_window)
open SiteRead (tableBounds exactCounts full_stage_degree)
open TerminalNullChoice.Stage (boxOffset)
open Totient (phi phi_le_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem degree_digits (ok : Γ ⊢[PRAAx] a.valid)
    (hN : Γ ⊢[PRAAx] le (num 4) a.N) (sites : Γ ⊢[PRAAx] le a.D a.N)
    (rankSize : Γ ⊢[PRAAx] le a.rank a.N)
    (offset : Γ ⊢[PRAAx] le (boxOffset a.m a.h a.j a.g) (a.x*a.b))
    (cube : Γ ⊢[PRAAx] le (pw a.N (num 3)) a.b)
    (base : Γ ⊢[PRAAx] a.b ≐ weightBase a.D a.N) :
    Γ ⊢[PRAAx] lt a.degree (pw a.p (pw a.N (num 8))) := by
  have square := a.degree_square ok (le_trans (le_succ_self _) hN) sites rankSize offset cube
  unfold valid at ok
  ipra_rcases ok as ⟨hp,_,hD,hx,hxN,_⟩
  have pos := le_trans hx hxN
  have width := (weight_base_window a.D a.N hD pos sites).andE₂.andE₂
  have scale : Γ ⊢[PRAAx] le (two*succ (num 4)) (pw a.N two) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 4 2).eqSymm (by ipra_le 6)) (pw_le_pw two hN)
  have bound := square_lt_of_window (num 4) (num 6) two pos hp.andE₁ scale
    (lt_congr base.eqSymm (.eqRefl _) width)
  have eight : Γ ⊢[PRAAx] two + num 6 ≐ num 8 := by ipra_ring
  exact lt_of_le_of_lt square (lt_congr (.eqRefl _)
    (congrAp2 powF (congrAp2 powF eight (.eqRefl a.N)) (.eqRefl a.p)) bound)

/-- The combined payment needed for the remaining costs in the support estimate.
The argument r is any upper-bounded count, including the least exponent for L. -/
theorem slots_and_denominator (L r t V G Z : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid)
    (hN : Γ ⊢[PRAAx] le (num 4) a.N) (sites : Γ ⊢[PRAAx] le a.D a.N)
    (rankSize : Γ ⊢[PRAAx] le a.rank a.N)
    (offset : Γ ⊢[PRAAx] le (boxOffset a.m a.h a.j a.g) (a.x*a.b))
    (scale : Γ ⊢[PRAAx] le (pw a.N (num 13)) a.b)
    (base : Γ ⊢[PRAAx] a.b ≐ weightBase a.D a.N)
    (hp : Γ ⊢[PRAAx] le a.p a.N) (hL : Γ ⊢[PRAAx] le L a.N) (hr : Γ ⊢[PRAAx] le r a.N)
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    let Q := phi a.D
    let u := succ a.j*(Q*r*monus a.h one)
    let d := a.traceDegree t V a.rank G Z
    Γ ⊢[PRAAx] le (a.p*L*(slotCost a.p Q a.rank d+Q*u)) (two*(Q*(a.x*a.b))) := by
  intro Q u d
  have parts := ok
  unfold valid at parts
  ipra_rcases parts as ⟨_,_,_,hx,hxN,_,_,hm,hh,room,_⟩
  have pos := le_trans hx hxN
  have cube : Γ ⊢[PRAAx] le (pw a.N (num 3)) a.b :=
    le_trans (pw_le_pw_exp pos (by ipra_le!)) scale
  have eqn : Γ ⊢[PRAAx] d ≐ a.degree :=
    full_stage_degree (residueOrders a.D a.q a.x a.b) (residueWeights a.D a.places a.x a.N a.b)
      a.m a.h a.j a.g V G Z t Q a.rank hm hh room (le_refl _) columns hist
  have digits := lt_congr eqn.eqSymm (.eqRefl _) (a.degree_digits ok hN sites rankSize offset cube base)
  have slot := slot_cost_le a.p Q a.rank d _ digits
  have units := Common.mul_le_mul hp hL
  have dim := Common.mul_le_mul (Common.mul_le_mul rankSize rankSize) rankSize
  have first : Γ ⊢[PRAAx] le (a.p*L*(a.rank*a.rank*a.rank*pw a.N (num 8))) a.b :=
    le_trans (Common.mul_le_mul units (mul_le_mul_right _ dim))
      (le_congr (by ipra_pow_eq) (.eqRefl _) scale)
  have height : Γ ⊢[PRAAx] le (succ a.j*monus a.h one) a.N :=
    le_trans (mul_le_mul_left _ (Common.monus_le_self _ _)) (le_trans (le_add_left _ _) rankSize)
  have hQ := le_trans (phi_le_self a.D) sites
  have layers := Common.mul_le_mul (Common.mul_le_mul hQ hr) height
  have fifth : Γ ⊢[PRAAx] le (pw a.N (num 5)) a.b :=
    le_trans (pw_le_pw_exp pos (by ipra_le!)) scale
  have second : Γ ⊢[PRAAx] le (a.p*L*(Q*r*(succ a.j*monus a.h one))) a.b :=
    le_trans (Common.mul_le_mul units layers) (le_congr (by ipra_pow_eq) (.eqRefl _) fifth)
  ipra_le [u,slotCount] 𝔞 (a.p*L)*sl slot + 𝔞 Q*(sl first + sl second) + 𝔞 (two*Q*a.b)*sl hx

#print axioms degree_digits
#print axioms slots_and_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
