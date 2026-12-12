import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalGainTranspose
import IPRADerivations.Core.SumOrder

/-! A uniform error in the logarithm column pays exactly its
corresponding unweighted place mass in the original gain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainMeshFold

open_ipra
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeGainTranspose (matrix row_sum placeFirst exchange)
open TerminalOriginalGainTranspose (aParameters totalParameters)
open TerminalOriginalPrimeGainSum (aBody totalBody)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBound (w w' mask : PTm 2) (A B C N y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift A*inst2 w (var 0) (Syn.shift y))
      (Syn.shift B*inst2 w' (var 0) (Syn.shift y)+Syn.shift C*inst2 mask (var 0) (Syn.shift y)))

/-- Change only the logarithm weights. The exact original local
place and prime indices, and the underlying direction, remain shared. -/
theorem compare (f data w w' mask : PTm 2) (A B C N Q y : PTm n)
    (dominates : Γ ⊢[PRAAx] rowBound w w' mask A B C N y) :
    Γ ⊢[PRAAx] le (A*placeFirst f data w N Q y)
      (B*placeFirst f data w' N Q y+C*placeFirst f data mask N Q y) := by
  let x := pairT Q y
  have bound := sum_scaled_le_weighted_pair (Γ := Γ)
    (oB (matrix f data w)) (oB (matrix f data w')) (oB (matrix f data mask)) A B C x x x N (by
      ipra_enter [inside] using [x]
      let p : PTm (n+1) := var 0
      let Q' := Syn.shift Q
      let y' := Syn.shift y
      let P := ap2 (sumF f) Q' (inst2 data p y')
      ipra_rw [row_sum f data w p Q' y',row_sum f data w' p Q' y',row_sum f data mask p Q' y']
      have comparison := mul_le_mul_right P (dominates.allOpen.wk.impE inside)
      exact le_congr (by dsimp only [P,p,Q',y',Syn.shift]; ipra_ring) (by dsimp only [P,p,Q',y',Syn.shift]; ipra_ring) comparison)
  exact le_congr (congrMul (.eqRefl A) (exchange f data w N Q y))
    (congrAdd (congrMul (.eqRefl B) (exchange f data w' N Q y))
      (congrMul (.eqRefl C) (exchange f data mask N Q y))) bound

theorem class_one (s : SourceData) (w w' mask : PTm 2) (A B C N y : PTm n)
    (dominates : Γ ⊢[PRAAx] rowBound w w' mask A B C N y) :
    Γ ⊢[PRAAx] le (A*TerminalOriginalGainTranspose.classOne s w N y)
      (B*TerminalOriginalGainTranspose.classOne s w' N y+C*TerminalOriginalGainTranspose.classOne s mask N y) :=
  compare aBody (aParameters s) w w' mask A B C N (scalarAt s.conductor y) y dominates

theorem all_units (s : SourceData) (w w' mask : PTm 2) (A B C N y : PTm n)
    (dominates : Γ ⊢[PRAAx] rowBound w w' mask A B C N y) :
    Γ ⊢[PRAAx] le (A*TerminalOriginalGainTranspose.allUnits s w N y)
      (B*TerminalOriginalGainTranspose.allUnits s w' N y+C*TerminalOriginalGainTranspose.allUnits s mask N y) :=
  compare totalBody (totalParameters s) w w' mask A B C N (scalarAt s.conductor y) y dominates

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainMeshFold
