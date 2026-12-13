import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousTranspose

/-! Specialize to the actual direction list. The source and slot
address bounds follow from its construction and from the sparse transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directionTranspose (Y G C m Q N : PTm n) :=
  sparseTranspose (linearMatrix Y G C m Q N) m (slotCount Q N) (volume Q N m)
ipra_subst directionTranspose [subst_sparseTranspose,subst_linearMatrix,subst_slotCount,subst_volume]

theorem direction_transpose_range (Y G C m Q N : PTm n) :
    Γ ⊢[PRAAx] linearInRange (directionTranspose Y G C m Q N) (slotCount Q N)
      (volume Q N m) (slotCount Q N) :=
  sparse_transpose_range _ _ _ _

theorem direction_kernel_transpose (Y G C m Q N d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) (slotCount Q N)))
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (volume Q N m)))
    (di : Γ ⊢[PRAAx] digitTotal (succ d) (slotCount Q N) i ≐ d)
    (dj : Γ ⊢[PRAAx] digitTotal (succ d) (volume Q N m) j ≐ d) :
    let U := volume Q N m
    let S := slotCount Q N
    let T := pw (succ d) S
    Γ ⊢[PRAAx] exponentCoefficient (directionKernel Y G C m Q N (succ d) i)
      (d * pw (succ d) U) j ≐
      exponentCoefficient (dividedPrefix (directionTranspose Y G C m Q N)
        S (succ d) T (degreeCounts (succ d) j U) U) (d*T) i :=
  divided_entry_transpose _ _ _ _ _ _ _ (linear_in_range _ _ _ _ _ _) hi hj di dj

#print axioms direction_transpose_range
#print axioms direction_kernel_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
