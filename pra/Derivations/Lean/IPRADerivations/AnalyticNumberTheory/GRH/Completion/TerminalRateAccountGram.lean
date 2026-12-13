import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCoefficients

/-! Use the ambient Gram estimate for either sign of the scalar prices. The assigned scalar bounds need not be the coarse library bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalRateChainBalance (margin)
open TerminalTraceGram (Data)
open TerminalIndexCofinal (copiesAt)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalRateSchedule (window)
open TerminalLatticeSample (OrbitSample Readings fieldInput orbitRequirements allowance rateReading)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalLatticeSample (primarySide compile admissible advanceGrid)
open TerminalGeneratorFilling (filling)
open TerminalModelNumerals (Generated)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRankNullityCriterion (rank_bound)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry)
open SpreadColumnBasis (boundary rank_of_coisometry)
open TerminalReferenceGram (full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize)

open TerminalContext (Uses close shape_of_rows identity_of_entries)
open TerminalLatticeSample (OrbitSample primaryChecks combinedGrid filledLoss source_of_field)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {s : Inputs} {t : PTm 1}
variable {p : OrbitSample s t} {h k : PTm 1}

private theorem both (g : Generated M x) (a : Data 1) (L r K J V u D : PTm 1)
    (e : Arch) (uses : Uses (theory M x) Γ)
    (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hx : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K) (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] zle (expense D (sizeAt a L K)) e.covolume)
    (fit : Γ ⊢[PRAAx] le (advanceGrid a L K J V) u) :
    let d := compile a L r u
    let b := margins e D a.columns K
    (primarySide r b d d.conjugate ⋏ primarySide r b d d.original) ∈ theory M x := by
  intro d b
  refine And.intro ?_ ?_
  · exact side g {a with original := a.conjugate} L r K J V u D e.covolume uses
      ha hb hx hr hf fit hd cost
  · exact side g a L r K J V u D e.covolume uses ha hb hx hr hf fit hd cost

private theorem gram (g : Generated M x) (p : OrbitSample s t) (a : Prices)
    (uses : Uses (theory M x) Γ)
    (hl : Γ ⊢[PRAAx] lt p.l (tableSize p.S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt p.S p.q p.l)))
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (hx : Γ ⊢[PRAAx] le one p.a.support)
    (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns p.R) (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns p.R)
    (field : Γ ⊢[PRAAx] TerminalLatticeSample.fieldInput p.data p.L p.r)
    (hd : Γ ⊢[PRAAx] le one (unitCost p))
    (cost : Γ ⊢[PRAAx] zle (budget p).covolume a.covolume) :
    determinants p a ∈ theory M x := by
  have marking := full_of_cell p.S p.q p.l hl ht
  have onto := rank_of_coisometry p.Q p.a.columns p.R sq iso
  have pos := le_trans hv (le_congr onto (.eqRefl _) (rank_bound _ _ _))
  have rows := le_trans (OrderTactics.one_le_of_mul_left pos) marking.andE₁
  have sizes := (SpreadGreedyStack.fields (Γ := Γ) p.j₀ p.d p.a.columns p.m p.request).andE₂.andE₂
  have eRank := boundary s cutoffCoordinate t p.M p.T p.a.columns p.m p.y sizes.andE₁ sizes.andE₂
  have hr := le_congr eRank.eqSymm (.eqRefl _) (rank_le_rows _ _ _)
  exact both g p.data p.L p.r p.margins.filling (filledLoss p.data p.margins one) p.V p.u
    (unitCost p) (a.arch p) uses (source_of_field _ _ _ field) rows hx hr marking.andE₂.andE₁ hd
    cost (le_trans (le_add_left _ _) (p.grid_ready (Γ := Γ)))

theorem Tests.determinants_of_size {prime : PTm 1} (gen : Generated M x)
    (u : Tests s t (theory M x) p prime h k) (a : Prices)
    (hd : le one (unitCost p) ∈ theory M x)
    (cost : zle (budget p).covolume a.covolume ∈ theory M x) :
    determinants p a ∈ theory M x := by
  have max := maximal M x
  have sq := shape_of_rows max _ _ _ u.rows u.cols
  have iso := identity_of_entries max _ _ u.orth
  have use := prepend u.cellIndex <| prepend u.occupied <| prepend (u.columns max) <|
    prepend u.support <| prepend sq <| prepend iso <| prepend u.field <| prepend hd <|
    prepend cost (by simp [Uses] : Uses (theory M x) [])
  have read := item use
  exact gram gen p a use (read 0) (read 1) (read 2) (read 3) (read 4) (read 5) (read 6) (read 7) (read 8)

#print axioms Tests.determinants_of_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
