import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetDual

/-! Every live divided coefficient comes from a live ordinary direction
coefficient, so bounds for the ordinary row also control the transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direction_kernel_zero (Y G C m Q N d i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
    (z : Γ ⊢[PRAAx] exponentCoefficient (directionRow Y G C m Q N (succ d) i)
      (d * pw (succ d) (volume Q N m)) j ≐ qzero) :
    Γ ⊢[PRAAx] exponentCoefficient (directionKernel Y G C m Q N (succ d) i)
      (d * pw (succ d) (volume Q N m)) j ≐ qzero :=
  (direction_kernel_coefficient _ _ _ _ _ _ _ _ _ degree).eqTrans
    ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _))

theorem direction_weight_zero (Y G C m Q N d i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
    (z : Γ ⊢[PRAAx] exponentCoefficient (directionRow Y G C m Q N (succ d) i)
      (d * pw (succ d) (volume Q N m)) j ≐ qzero) :
    let U := volume Q N m
    let K := directionKernel Y G C m Q N (succ d) i
    Γ ⊢[PRAAx] pullbackEntry d U K (d * pw (succ d) U) j ≐ scalarZero :=
  pullback_entry_zero _ _ _ _ _ (direction_kernel_zero _ _ _ _ _ _ _ _ _ degree z)

#print axioms direction_kernel_zero
#print axioms direction_weight_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
