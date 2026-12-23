import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCombined
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateExactFees

/-! # Pricing the combined row on the chosen prime range

Choose the cutoff before computing the three signed ceilings. In
particular the cutoff can use just the denominator of the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open TerminalCorrectedPrice (cost)
open TerminalEmbeddingSource (fees)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart Budget)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateExactFees (Arch ceil bounds)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)}

theorem measured_of_combined (z : SourceData) (h r N D M L u : PTm 1) (C : ZB)
    (b : Budget) (arch : ZT 1) (ok : Γ ⊢[PRAAx] valid z (var 0))
    (inside : Γ ⊢[PRAAx] le z.far N)
    (fit : Γ ⊢[PRAAx] b.fits) (ha : Γ ⊢[PRAAx] zle arch (b.arch u))
    (hf : Γ ⊢[PRAAx] cost C N h D M L (b.finite u)) :
    let w := column M L
    Γ ⊢[PRAAx] measured D (fact L) (fact z.far) (valuationClearing z h) r z.lifts z.rank
      (allUnits z w z.far (var 0)) u b arch ((weighted (combinedRow z h r C) w).sum N (var 0)) := by
  intro w
  refine measured_of_split _ _ _ _ _ _ _ _ _ _ _ _ fit ha ?_
  have read := combined_row_sum z h r C w N ok inside
  unfold cost at hf
  ipra_zle [valuationClearing,w] 𝔞 (z.baseLogDen*z.baseLogDen*fact z.far)*zsl hf
    with -𝔞 D*ZT.toZ_eq read

variable (a : Chart) (N D M L : PTm 1)

def stackPrice (R : ZB) :=
  ceil (ZT.ofNat D*(weighted (fees R one a.degree) (column M L)).sum N (var 0))
    (a.clearing*fact L)

def chartStackBudget (b : Arch) : Budget :=
  let i := stackPrice a N D M L a.index
  let g := stackPrice a N D M L a.gamma
  let v := stackPrice a N D M L a.volume
  ⟨b.covolume,b.short,b.gamma,b.volume,i,g,v,b.gamma+g,b.volume+v⟩

theorem measured_of_chart (z : SourceData) (r : PTm 1) (b : Arch) (arch : ZT 1)
    (ok : Γ ⊢[PRAAx] valid z (var 0)) (inside : Γ ⊢[PRAAx] le z.far N)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one a.power) :
    let k := chartStackBudget a N D M L b
    let w := column M L
    (Γ ⊢[PRAAx] zle arch (k.arch a.auxiliary)) →
    (Γ ⊢[PRAAx] measured D (fact L) (fact z.far) (valuationClearing z a.clearing) r z.lifts z.rank
      (allUnits z w z.far (var 0)) a.auxiliary k arch
      ((weighted (combinedRow z a.clearing r a.combined) w).sum N (var 0))) := by
  intro k w ha
  have h : Γ ⊢[PRAAx] le one (a.clearing*fact L) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hp) (GammaEulerMesh.factorial_positive L)
  have each (R : ZB) : Γ ⊢[PRAAx] cost (fees R one a.degree) N a.clearing D M L
      (stackPrice a N D M L R) :=
    (bounds (ZT.ofNat D*(weighted (fees R one a.degree) w).sum N (var 0)) _ h).andE₁
  refine measured_of_combined z a.clearing r N D M L a.auxiliary a.combined k arch ok inside
    (.andI (IntOrder.zle_refl _) (IntOrder.zle_refl _)) ha ?_
  exact TerminalEmbeddingCost.paid a.index a.gamma a.volume a.auxiliary a.degree one
    N a.clearing D M L _ _ _ _ (each a.index) (each a.gamma) (each a.volume) (IntOrder.zle_refl _)

#print axioms measured_of_combined
#print axioms measured_of_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
