import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageNetwork
import IPRADerivations.Foundations.PowerTactics

/-! # A quadratic bound for the degree of a prime stage

The total number of boxes is independent of the marks. It is the sum
of an order, a weighted height and a fixed offset over each site. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open PrimeRemainderPlaceWeights (place_weight_bounds)
open ReducedResidues (labels)
open TerminalNullChoice.Stage (boxOffset)
open Totient (phi phi_le_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_box_le (D q places x N b m J : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (D*N) b) :
    Γ ⊢[PRAAx] le (boxTotal (residueOrders D q x b) (residueWeights D places x N b) m J (phi D))
      (phi D*(x*b+(m*b+J))) := by
  apply sum_le_uniform_bound boxRow
  ipra_enter [hi] with [hD,hx,hN,hb,div] using [subst_residueOrders,subst_residueWeights,phi,dvd,rem]
  ipra_scope i sh Δ shifting [D,q,places,x,N,b]
  have reads := actual_weights (Γ := Δ) D' q' places' x' N' b'
  ipra_specialize reads at i as row with [hi] using [weightRows,subst_weightAt]
  let τ := entry (labels D') i
  have cap := (place_weight_bounds (TerminalOriginalPrimeGain.selected places' τ)
    D' x' N' b' hD hx hN hb div).andE₂.andE₂.andE₁
  have mask := Common.eqb_le_one (Γ := Δ) (rem τ q') (rem one q')
  ipra_rw [box_row_at]
  exact Common.add_le_add (le_congr row.andE₁.eqSymm (one_mul _) (mul_le_mul_right _ mask))
    (add_le_add_right _ (mul_le_mul_left _ (le_congr row.andE₂.eqSymm (.eqRefl _) cap)))

namespace PrimeStage

variable (a : PrimeStage n)

theorem degree_square (ok : Γ ⊢[PRAAx] a.valid)
    (hN : Γ ⊢[PRAAx] le (num 3) a.N) (sites : Γ ⊢[PRAAx] le a.D a.N)
    (rankSize : Γ ⊢[PRAAx] le a.rank a.N)
    (offset : Γ ⊢[PRAAx] le (boxOffset a.m a.h a.j a.g) (a.x*a.b))
    (cube : Γ ⊢[PRAAx] le (pw a.N (num 3)) a.b) :
    Γ ⊢[PRAAx] le a.degree (a.b*a.b) := by
  unfold valid at ok
  ipra_rcases ok as ⟨_,_,hD,hx,hxN,hb,div,_⟩
  let Q := phi a.D
  have hQ := le_trans (phi_le_self a.D) sites
  have hm : Γ ⊢[PRAAx] le a.m a.N := le_trans (le_add_right _ _) rankSize
  have size : Γ ⊢[PRAAx] le (a.N*a.N*a.N) a.b := le_congr (by ipra_pow_eq) (.eqRefl _) cube
  refine le_trans (residue_box_le a.D a.q a.places a.x a.N a.b a.m
    (boxOffset a.m a.h a.j a.g) hD hx hxN hb div) ?_
  ipra_le [Q] 𝔞 Q*sl offset + 𝔞 (two*Q*a.b)*sl hxN + 𝔞 (Q*a.b)*sl hm +
    𝔞 (num 3*a.N*a.b)*sl hQ + 𝔞 (a.N*a.N*a.b)*sl hN + 𝔞 a.b*sl size

#print axioms degree_square

end PrimeStage

#print axioms residue_box_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
