import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionBoundedSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionObservedSchedule

/-! On the funded schedule the last real observation suffices for
the full complex contour. The longer source used at the real
centres still supplies the original complex rows. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionVertexEndpoint (comparisons)
open RHContourQueryWeights (allowance fits_of_bounds)
open RationalGaussianEmbedding (axis)

variable {Γ : List (Fm PTm 1)} (a : Data) (W D c t F P₀ κ : PTm 1)

def terminal (G : PTm 3) :=
  let r := a.request W D c t F P₀ κ
  let P := a.level W D c t F P₀
  r.terminalTest W D c P (r.longGrid (r.initialLength W D c P)) G a.A

theorem estimates (G : PTm 3) (hN : Γ ⊢[PRAAx] le (num 100) a.N)
    (hK : Γ ⊢[PRAAx] axis a.K) (hκ : Γ ⊢[PRAAx] axis κ)
    (hU : Γ ⊢[PRAAx] bounded a.K a.U one) (hV : Γ ⊢[PRAAx] bounded κ a.V one)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (test : Γ ⊢[PRAAx] a.terminal W D c t F P₀ κ G) :
    let r := a.request W D c t F P₀ κ
    Γ ⊢[PRAAx] r.rule.regular a.N a.y ⋏ r.rule.covers a.N a.y ⋏ comparisons r.rule a.N a.y := by
  intro r
  let P := a.level W D c t F P₀
  let L := r.initialLength W D c P
  ipra_rcases a.funds (Γ := Γ) W D c t F P₀ κ as ⟨he,hp,hk,_⟩
  ipra_rcases a.floors (Γ := Γ) W D c t F P₀ κ r.extra r.p as ⟨hl,hP,_,_⟩
  ipra_rcases a.budget κ r.extra r.p he hp as ⟨hc,cap,_,_,ha⟩
  have rows := r.slacks_long_of_bounds L a.U a.V hU hV hN hK hκ (le_add_right _ _)
  have fits := fits_of_bounds (Γ := Γ) a.U a.V r.l r.C (le_refl _)
  ipra_split!
  · exact a.regular κ r.extra r.p hU hV
  · exact r.scheduled_observed W D c P (allowance a.U a.V r.l) (r.longGrid L) G a.A
      hN hK hκ hc fits cap hw hd hl ha hP hk rows test
  · exact a.vertices κ r.extra r.p hN hK hκ hU hV he hp

#print axioms estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Data
