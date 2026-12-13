import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountTests

/-! Recover the upper tests in the generated theory from the projection and field data of an orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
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

open TerminalContext (Uses close shape_of_rows identity_of_entries)
open TerminalLatticeSample (OrbitSample primaryChecks combinedGrid filledLoss source_of_field)

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}
variable {p : OrbitSample s t} {prime h k : PTm 1}

theorem upper (g : Generated M x) (p : OrbitSample s t) (D : PTm 1)
    (uses : Uses (theory M x) Γ)
    (hl : Γ ⊢[PRAAx] lt p.l (tableSize p.S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt p.S p.q p.l)))
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (hx : Γ ⊢[PRAAx] le one p.a.support)
    (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns p.R) (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns p.R)
    (field : Γ ⊢[PRAAx] TerminalLatticeSample.fieldInput p.data p.L p.r)
    (hd : Γ ⊢[PRAAx] le one D) :
    let a := envelope p.base p.L p.margins.filling D p.S p.q p.l
    let z := rates a D p.a.columns
    let b := margins a D p.a.columns p.margins.filling
    (Γ ⊢[PRAAx] le (combinedGrid p.data p.L p.r z b (filledLoss p.data b one) p.V) p.u) →
    primaryChecks p.data p.L p.r z b p.S p.q p.l p.u ∈ theory M x := by
  intro a z b hu
  have marking := full_of_cell p.S p.q p.l hl ht
  have onto := rank_of_coisometry p.Q p.a.columns p.R sq iso
  have pos := le_trans hv (le_congr onto (.eqRefl _) (rank_bound _ _ _))
  have rows := le_trans (OrderTactics.one_le_of_mul_left pos) marking.andE₁
  have sizes := (SpreadGreedyStack.fields (Γ := Γ) p.j₀ p.d p.a.columns p.m p.request).andE₂.andE₂
  have eRank := boundary s cutoffCoordinate t p.M p.T p.a.columns p.m p.y sizes.andE₁ sizes.andE₂
  have hr := le_congr eRank.eqSymm (.eqRefl _) (rank_le_rows _ _ _)
  exact estimates g p.data p.L p.r p.margins.filling (filledLoss p.data b one) p.V p.u D
    p.S p.q p.l uses (source_of_field _ _ _ field) rows hx hr marking.andE₂.andE₁ hd hu

theorem Tests.upper_ready (g : Generated M x) (u : Tests s t (theory M x) p prime h k)
    (hd : le one (unitCost p) ∈ theory M x)
    (ez : p.rates = rates (budget p) (unitCost p) p.a.columns)
    (eb : p.margins = margins (budget p) (unitCost p) p.a.columns p.margins.filling) :
    primaryChecks p.data p.L p.r p.rates p.margins p.S p.q p.l p.u ∈ theory M x := by
  have max := maximal M x
  have sq := shape_of_rows max _ _ _ u.rows u.cols
  have iso := identity_of_entries max _ _ u.orth
  have use := prepend u.cellIndex <| prepend u.occupied <| prepend (u.columns max) <|
    prepend u.support <| prepend sq <| prepend iso <| prepend u.field <| prepend hd
    (by simp [Uses] : Uses (theory M x) [])
  have read := item use
  rw [ez,eb]
  refine upper g p _ use (read 0) (read 1) (read 2) (read 3) (read 4) (read 5) (read 6) (read 7) ?_
  have ready := (fun {Δ : List (Fm PTm 1)} (_ : Uses (theory M x) Δ) => p.grid_ready (Γ := Δ)) use
  rw [ez,eb] at ready
  exact ready

#print axioms upper
#print axioms Tests.upper_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
