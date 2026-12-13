import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeRow

/-! Live coefficients have the prescribed degree and fit the radix
horizon. Every column beyond this bound contributes zero to the jet. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direction_kernel_live (Y G C m Q N d i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient (directionKernel Y G C m Q N (succ d) i)
      (d * pw (succ d) (volume Q N m)) j ≐ qzero)) :
    let U := volume Q N m
    Γ ⊢[PRAAx] lt j (pw (succ d) U) ⋏ totalDegree (degreeCounts (succ d) j U) U ≐ d := by
  have w := degree_support_at _ _ _ _ _ _ (direction_kernel_support _ _ _ _ _ _ _ _ degree) live
  exact .andI (degree_word_bound _ _ _ _ w (le_refl _)) w.andE₂

theorem direction_kernel_tail (Y G C m Q N d i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
    (large : Γ ⊢[PRAAx] le (pw (succ d) (volume Q N m)) j) :
    Γ ⊢[PRAAx] exponentCoefficient (directionKernel Y G C m Q N (succ d) i)
      (d * pw (succ d) (volume Q N m)) j ≐ qzero :=
  degree_support_tail _ _ _ _ _ _ (direction_kernel_support _ _ _ _ _ _ _ _ degree)
    (le_refl _) large

theorem direction_weight_tail (Y G C m Q N d i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
    (large : Γ ⊢[PRAAx] le (pw (succ d) (volume Q N m)) j) :
    let U := volume Q N m
    let K := directionKernel Y G C m Q N (succ d) i
    Γ ⊢[PRAAx] pullbackEntry d U K (d * pw (succ d) U) j ≐ scalarZero :=
  pullback_entry_zero _ _ _ _ _ (direction_kernel_tail _ _ _ _ _ _ _ _ _ degree large)

#print axioms direction_kernel_live
#print axioms direction_kernel_tail
#print axioms direction_weight_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
