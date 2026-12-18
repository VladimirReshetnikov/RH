import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRadius
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramPilot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitChecks

/-! Recover the grid's inverse-height check from one fixed comparison matrix. No entry bound, marking proof or dimension test needs to be added to the orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRankNullityCriterion (rank_bound)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadInducedAction (coisometry)
open SpreadColumnBasis (boundary rank_of_coisometry)
open TerminalReferenceGram (full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize)

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def price (X : PTm 1) := pilotPrice X (p.base.rows*p.a.classes) p.a.columns
  (referenceRadius p.base p.L p.margins.filling)

def tracks (u X : PTm 1) := follows (referenceAt p.data p.L p.r p.u p.i) (p.base.rows*p.a.classes)
  p.a.columns u X

theorem height_ready (u X : PTm 1)
    (hl : Γ ⊢[PRAAx] lt p.l (tableSize p.S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt p.S p.q p.l)))
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (hx : Γ ⊢[PRAAx] le one p.a.support)
    (hi : Γ ⊢[PRAAx] lt p.i p.a.degree)
    (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns p.R) (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns p.R)
    (field : Γ ⊢[PRAAx] fieldInput p.data p.L p.r) (e : Γ ⊢[PRAAx] p.tracks u X) :
    Γ ⊢[PRAAx] le (heightAt p.data p.L p.r (referenceAt p.data p.L p.r p.u p.i)) (p.price X) := by
  have marking := full_of_cell p.S p.q p.l hl ht
  have onto := rank_of_coisometry p.Q p.a.columns p.R sq iso
  have pos := le_trans hv (le_congr onto (.eqRefl _) (rank_bound _ _ _))
  have rows := le_trans (OrderTactics.one_le_of_mul_left pos) marking.andE₁
  have sizes := (SpreadGreedyStack.fields (Γ := Γ) p.j₀ p.d p.a.columns p.m p.request).andE₂.andE₂
  have eRank := boundary s cutoffCoordinate t p.M p.T p.a.columns p.m p.y sizes.andE₁ sizes.andE₂
  have hr := le_congr eRank.eqSymm (.eqRefl _) (rank_le_rows _ _ _)
  have hu := le_trans (le_add_left _ _) (p.grid_ready (Γ := Γ))
  have caps := reference_radius p.data p.L p.r p.margins.filling (filledLoss p.data p.margins one)
    p.V p.u p.i (source_of_field _ _ _ field) rows hx hr marking.andE₂.andE₁ hi hu
  exact height_of_pilot _ _ _ u X _ (Common.one_le_mul _ _ rows (OrderTactics.one_le_of_mul_right pos)) caps e

#print axioms height_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
