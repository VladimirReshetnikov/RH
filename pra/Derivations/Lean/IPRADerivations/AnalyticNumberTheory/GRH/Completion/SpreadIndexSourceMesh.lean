import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! # The scheduled mesh absorbs the unweighted source sum

The common clearing denominator contains both the far cutoff and its
factorial. The schedule therefore covers the rounding remainder as
well as the corrected entries at all primes below that cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (mask)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule demand)
open TerminalRateClearing (coefficient denominator exact_scale)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B : PTm 1)

theorem denominator_cover (p : PTm 1)
    (hd : Γ ⊢[PRAAx] le one (denominator s x t B)) :
    let N := (data s x t B p).far
    Γ ⊢[PRAAx] le (fact N * N) (denominator s x t B) := by
  intro N
  let o := data s x t B p
  let h := fact (harmonicHorizon (atNear s x t))
  let a := h*(phi s.leftModulus*fact x) * TerminalRateClearing.common s x t *
    pw o.baseLogDen (num 3) * quo o.baseLogDen o.base
  have eq : Γ ⊢[PRAAx] denominator s x t B ≐ fact N * N * a := by
    change Γ ⊢[PRAAx] h*(phi s.leftModulus*(N*fact x))*fact N*TerminalRateClearing.common s x t*
      pw o.baseLogDen (num 3)*quo o.baseLogDen o.base ≐ _
    unfold a
    ipra_ring
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) eq hd)
  exact le_congr (Common.mul_one_right _) eq.eqSymm (mul_le_mul_left _ pos)

theorem unweighted_mesh (p I r : PTm 1) (z : Chart)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hp : Γ ⊢[PRAAx] le (data s x t B p).far p)
    (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le one z.degree)
    (hw : Γ ⊢[PRAAx] le one z.power) :
    let o := data s x t B p
    let c := schedule s x t B p I r z
    Γ ⊢[PRAAx] le (o.lifts*primeSum o mask) c.mesh := by
  intro o c
  let K := denominator s x t B
  have hK := (exact_scale s x t B sources.andE₁ sources.andE₂ large hB).andE₁
  have hn : Γ ⊢[PRAAx] le o.far (z.extent o) :=
    le_trans hp (le_trans (le_succ_self _) (le_add_right _ _))
  have cost := unweighted_demand o z.combined r z.clearing K (z.extent o)
    (factorial_positive _) hr (Common.one_le_mul _ _ hd hw) hn hK (denominator_cover s x t B p hK)
  have mesh := TerminalGainArchSharedClock.paid s x t I (succ (demand z o r K)) (z.extent o)
    sources.andE₁ sources.andE₂ large
  exact le_trans cost (le_trans (le_succ_self _) mesh.andE₂.andE₂.andE₁)

theorem selected_mesh (D r : PTm 1) (z : Chart)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit s x))
    (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le one z.degree)
    (hw : Γ ⊢[PRAAx] le one z.power) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    Γ ⊢[PRAAx] le (o.lifts*primeSum o mask) c.mesh := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have win := (TerminalRateSelected.selected s x t B D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂
  exact unweighted_mesh s x t B _ _ r z sources places hB win.andE₁ hr hd hw

#print axioms denominator_cover
#print axioms unweighted_mesh
#print axioms selected_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGain
