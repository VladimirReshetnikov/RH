import IPRADerivations.Algebra.FiniteSeries.SplitResidue
import IPRADerivations.Algebra.FiniteSeries.FourthPowerExtension

/-! # Linear return from a quartic extension

The two quadratic changes of parameter can be undone before or
after reduction. Keep the first I coordinates of the base, for
any I up to its width. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem fourth_linear_reduction (q p D S s u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] linearReduction quarticRetraction q (two*(two*D)) q D
      (fourthReturn q p D S s u δ) := by
  have a := fourth_split_linear q p D S s zero u δ hq hD
  exact linear_reduction_of_return _ _ _ _ _ _ _ _ _ _ _ a.andE₂.andE₁ a.andE₁.andE₂.andE₂.andE₂.andE₂

theorem quartic_return (q p D I S s t u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) :
    let F := two*(two*D)
    let x := quarticData q p D s t u
    let y := pairT (quarticReturn q p D S s u) (pairT p I)
    let g := coeffChain quarticRetraction projectBody
    Γ ⊢[PRAAx] linearReduction g p F p I y ⋏ residueReturn quarticEmbedding g p F I x y := by
  intro F x y g
  have pos := le_trans Common.one_le_two hq
  have a := quartic_split_linear q p D S s t u hq hD
  have back := a.andE₁.andE₂.andE₂.andE₂
  have lin := linear_reduction_of_return _ _ _ _ _ _ _ _ _ _ _ a.andE₂.andE₁ back.andE₂
  refine split_residue _ _ _ _ _ _ _ _ _ pos hp hd hi back.andE₁ a.andE₂.andE₂ ?_ lin
  exact reduced_chain _ _ _ _ _ _ (monic_eval_output _ _ _ _ _ _ pos)

theorem fourth_return (q p D I S s t u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) :
    let F := two*(two*D)
    let x := fourthData q p D s t u δ
    let y := pairT (fourthReturn q p D S s u δ) (pairT p I)
    let g := coeffChain quarticRetraction projectBody
    Γ ⊢[PRAAx] linearReduction g p F p I y ⋏ residueReturn quarticEmbedding g p F I x y := by
  intro F x y g
  have pos := le_trans Common.one_le_two hq
  have a := fourth_split_linear q p D S s t u δ hq hD
  have back := a.andE₁.andE₂.andE₂.andE₂
  have lin := fourth_linear_reduction q p D S s u δ hq hD
  refine split_residue _ _ _ _ _ _ _ _ _ pos hp hd hi back.andE₁ a.andE₂.andE₂ ?_ lin
  exact reduced_chain _ _ _ _ _ _ (monic_eval_output _ _ _ _ _ _ pos)

#print axioms fourth_linear_reduction
#print axioms quartic_return
#print axioms fourth_return

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
