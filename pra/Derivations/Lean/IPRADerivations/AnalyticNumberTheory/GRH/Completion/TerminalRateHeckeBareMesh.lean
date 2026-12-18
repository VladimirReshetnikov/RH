import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBareInputs

/-! # The scheduled mesh already covers the raw signed lift columns

The reserved chart includes the size of both signs of every lift
column. Its mesh covers the original row even with zero extra reserve.
No size hypothesis on a product of prime powers is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.NormModels

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimePadding (size_reserve constant padding)
open TerminalEmbeddingSource (fees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (size size_neg size_net size_add size_fees_add)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open private mesh_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTransfer

variable {Γ : List (Fm PTm 1)} (d : NormModels)

theorem rows_mesh (s : Inputs) (t B D r v : PTm 1) (z : Chart) (I : ReservedParts)
    (hk : Γ ⊢[PRAAx] le one (denominator s cutoffCoordinate t B))
    (hd : Γ ⊢[PRAAx] le one z.degree) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let N := z.extent o
    let W := d.extra s t B o z v I
    let y := reserveChart z W
    let c := schedule s x t B p D r y
    Γ ⊢[PRAAx] le one c.mesh ⋏ le (c.mesh*N) c.horizon ⋏
      le (size (fees I.rows one o.lifts) N (var 0)) c.mesh := by
  intro x p o N W y c
  let A := (d.inverse s t B z I).padRows I.reserve
  let R := fees A.rows one o.lifts
  let G := gammaError z A.scalar d.H.count
  let mass := fun U => size U N (var 0)
  have raw : Γ ⊢[PRAAx] le (mass (fees I.rows one o.lifts)) (mass R) :=
    le_congr (.eqRefl _) (size_fees_add I.rows (padding (constant I.reserve)) one o.lifts N
      (var 0)).eqSymm (le_add_right _ _)
  have table : Γ ⊢[PRAAx] le (mass R) (mass (A.table o v)) :=
    le_congr (size_neg R _ _) (size_net (A.scalar.feeSum A.count) (-R) v N (var 0)).eqSymm
      (le_add_left _ _)
  have combined : Γ ⊢[PRAAx] le (mass (A.table o v)) (mass W) :=
    le_congr (.eqRefl _) (size_add (A.table o v) G N (var 0)).eqSymm (le_add_right _ _)
  have reserve : Γ ⊢[PRAAx] le (two*z.degree*mass W) (mass (volumeRow y)) := by
    have h := size_reserve (Γ := Γ) z.volume W z.degree N (var 0)
    rw [at_variable] at h
    exact h
  have clock := mesh_bounds s x t B p D r y hk
  refine .andI clock.andE₁ (.andI clock.andE₂.andE₁ ?_)
  have twice : Γ ⊢[PRAAx] le (two*mass (volumeRow y)) c.mesh := clock.andE₂.andE₂
  ipra_le! with [raw,table,combined,reserve,twice,hd] using [mass]

#print axioms rows_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.NormModels
