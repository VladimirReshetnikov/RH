import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistJacobiWindowReadback
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiSquarefreeEnergy

/-! # Complete energy of literal squarefree Jacobi windows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarefreeWindowBudget

open_ipra
open JacobiMeanZero (positiveBody negativeBody)
open TwistDyadicIntervalBound (energyBudget energyFrom subst_rowEnergy)
open JacobiSquarefreePeel (squarefree)
open TwistJacobiWindowReadback (prefixWeights window_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact squarefree contraction supplies both endpoint squares and the terminal dyadic average. -/
theorem squarefree_budget (m : PTm n) (hm : Γ ⊢[PRAAx] le two m)
    (odd : Γ ⊢[PRAAx] par m ≐ one) (free : Γ ⊢[PRAAx] squarefree m) :
    Γ ⊢[PRAAx] energyBudget (perB positiveBody) (perB negativeBody) m (pairT m m) := by
  unfold energyBudget energyFrom
  ipra_enter [length] with [hm, odd, free] using [subst_rowEnergy, subst_pairT, squarefree, subst_ap2]
  let M := Syn.shift (Syn.shift m)
  let L : PTm (n+2) := var 0
  have pos := Common.pos_of_two_le hm
  have bound := JacobiSquarefreeEnergy.squarefree_energy_le prefixWeights M L hm odd free
  let Δ := le L M :: Γ.map (Fm.shift ∘ Fm.shift)
  have read := JacobiTransformEnergy.output_energy_read (Γ := Δ) prefixWeights M L
  exact window_le (var 1) L M pos length (le_congr read (.eqRefl _) bound)

#print axioms squarefree_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarefreeWindowBudget
