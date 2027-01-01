import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPlaceOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroColumnUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramBlocks

/-! # Reading diagram rows in residue order

The three blocks distinguish the principal class, the selected places
and the remaining residues. A matching residue gives the same row
in the actual tables, for every lift and row index. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open PrimeRemainderPlaceWeights (offWeight weight_selected weight_unselected)
open ReducedResidues (labels label)
open TerminalGainArchDiagramPrograms (input rows read)
open TerminalGainArchLiftDiagrams (size subst_size)
open TerminalNullFrame (weightAt weightRows subst_weightAt actual_weights residueOrders residueWeights)
open TerminalOriginalPrimeGain (selected)
open TerminalRateDiagramRows (rowProgram)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem size_congr (k r j a : PTm n) {X Y W Z : PTm n}
    (hx : Γ ⊢[PRAAx] X ≐ Y) (hw : Γ ⊢[PRAAx] W ≐ Z) :
    Γ ⊢[PRAAx] size k r X W j a ≐ size k r Y Z j a := by
  ipra_rw [hx,hw] using [subst_size]

theorem ordered_rows (Q q places x N b P S i u j k r a : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (phi Q))
    (hc : Γ ⊢[PRAAx] placeCases i P S q places (label Q u)) :
    Γ ⊢[PRAAx] inst2 rowProgram a
        (pairT i (ThreeBlocks.data P S (pairT zero (pairT j (input k r (x*b) b (offWeight x N b)))))) ≐
      size k r (entry (residueOrders Q q x b) u) (entry (residueWeights Q places x N b) u) j a := by
  have hw := actual_weights (Γ := Γ) Q q places x N b
  have e : Γ ⊢[PRAAx] weightAt (residueOrders Q q x b) (residueWeights Q places x N b)
      (labels Q) q places x N b u := by
    ipra_elim hw at u with [hu] using [weightRows,subst_weightAt]
  let w := offWeight x N b
  let y := pairT zero (pairT j (input k r (x*b) b w))
  let f := rows true false
  let g := rows false true
  let h := rows false false
  unfold placeCases at hc
  ipra_cases hc as [front,tail] with [e]
  · ipra_rcases front as ⟨lo,principal,off⟩
    have order := e.andE₁.eqTrans ((congrMul principal (.eqRefl _)).eqTrans (one_mul _))
    have weight := e.andE₂.eqTrans (weight_unselected _ _ _ _ off)
    exact (ThreeBlocks.first f g h a S y lo).eqTrans
      ((read true false a zero j k r (x*b) b w).eqTrans
        (size_congr k r j a order weight).eqSymm)
  · ipra_cases tail as [middle,last] with [e]
    · ipra_rcases middle as ⟨lo,hi,other,on⟩
      have order := e.andE₁.eqTrans ((congrMul other (.eqRefl _)).eqTrans (zero_mul _))
      have weight := e.andE₂.eqTrans (weight_selected _ _ _ _ on)
      exact (ThreeBlocks.middle f g h a y lo hi).eqTrans
        ((read false true a zero j k r (x*b) b w).eqTrans
          (size_congr k r j a order weight).eqSymm)
    · ipra_rcases last as ⟨lo,other,off⟩
      have order := e.andE₁.eqTrans ((congrMul other (.eqRefl _)).eqTrans (zero_mul _))
      have weight := e.andE₂.eqTrans (weight_unselected _ _ _ _ off)
      exact (ThreeBlocks.last f g h a y lo).eqTrans
        ((read false false a zero j k r (x*b) b w).eqTrans
          (size_congr k r j a order weight).eqSymm)

#print axioms size_congr
#print axioms ordered_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
