import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCyclic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScheduledPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftPrices

/-! # Recover both input prices from the lift operators

The archimedean row uses the two logarithm bounds at each lift.
The finite row uses the exact projector cost and the two signed
determinant valuations. All remaining fields used in the scheduled
comparison are overwritten by the plane and the dyadic norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open RationalDivision (divide)
open RationalLiftCompression (Lift)
open RationalMonicConstant (constant)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Projection)
open TerminalCorrectedGram (Data)
open TerminalLocalHeight (Chart)

namespace CyclicInputs

variable {Γ : List (Fm PTm 1)} (d : CyclicInputs) (b : LocalField) (a : Data 1)
  (G V : PTm 2) (q p m N : PTm 1) (u w : ZB)

def withLiftCost (cost : ZB) : PriceInputs :=
  let l := d.inputs b a N
  let rows := d.U.pairingRows d.X d.Y (a.degree*b.power N)
  let unit : NormInput := ⟨one,zero,zero,one,one,one,one,one,one,ZT.ofNat zero⟩
  ⟨unit,Projection.repeatedPlane one one,l.F.evaluation,l.H.evaluation,
    l.F.action,l.F.exponents,l.H.action,l.H.exponents,one,one,zero,one,one,one,ZT.ofNat zero,
    rows,cost,rows⟩

def priceInputs : PriceInputs := d.withLiftCost b a N (d.U.L.energyRow u w d.U.u)

def geometricTests :=
  let D := a.degree
  let ref := constant (divide (d.X.scalar m) (d.Y.scalar m)) (b.size D)
  d.U.levelData d.X d.Y d.T d.T' a.columnCount m N
    (b.reads D G V ⋏ (d.monic b a N).volumeTest b a m)
    (d.F.tests b D ref one q p ⋏ d.H.tests b D (b.A D) two q p)

theorem tests_exact (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.tests b a G V q p m N (d.priceInputs b a N u w).rows :=
  d.U.charged_of_raw d.X d.Y (d.U.rawLevels_exact d.X d.Y (a.degree*b.power N) h)

theorem energies_exact (Z : PTm 2) (K : PTm 1)
    (h : Γ ⊢[PRAAx] d.U.L.energyData Z u w m d.U.u K) :
    Γ ⊢[PRAAx] d.U.L.energies Z u w (d.priceInputs b a N u w).cost m d.U.u K (var 0) :=
  Lift.energies_exact h

/-- Neither the initial norm and projection nor any other auxiliary
field influences the final test and reserve. -/
theorem scheduled_eq (I : PriceInputs) (R : NormModels) (s : Inputs)
    (t B D r : PTm 1) (z : Chart) (v q₁ q₂ O J : PTm 1)
    (hcost : I.cost = d.U.L.energyRow u w d.U.u)
    (hrows : I.rows = d.U.pairingRows d.X d.Y (a.degree*b.power N)) :
    let A := d.priceInputs b a N u w
    let F := fun (P : PriceInputs) =>
      (P.withScheduled R s t B D r z v q₁ q₂ O J).envelope s t B D q₁ q₂
    I.scheduledTest R s t B D r z v q₁ q₂ O J =
      A.scheduledTest R s t B D r z v q₁ q₂ O J ∧ F I = F A := by
  cases I
  dsimp only at hcost hrows
  subst_vars
  exact ⟨rfl,rfl⟩

#print axioms tests_exact
#print axioms energies_exact
#print axioms scheduled_eq

end CyclicInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
