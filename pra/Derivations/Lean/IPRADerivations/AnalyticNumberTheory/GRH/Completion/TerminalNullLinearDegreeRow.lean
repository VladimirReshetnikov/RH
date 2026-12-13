import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreePrefix

/-! A homogeneous slot word produces a homogeneous source row.
The factorial denominator of the divided kernel cannot enlarge its support. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_row_support (M m N T U e k : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ T) e N) N ≐ k)
    (room : Γ ⊢[PRAAx] le k T) :
    let H := pw (succ T) U
    Γ ⊢[PRAAx] degreeSupport (linearRow M m N (succ T) H e) (k*H) T U k := by
  have h' := linear_prefix_support M m (degreeCounts (succ T) e N) T U N N h
    (le_congr degree.eqSymm (.eqRefl _) room) (le_refl _)
  dsimp only at h'
  ipra_rw [degree] at h' using [subst_degreeSupport]
  exact h'

theorem direction_row_support (Y G C m Q N d i : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d) :
    let U := volume Q N m
    Γ ⊢[PRAAx] degreeSupport (directionRow Y G C m Q N (succ d) i)
      (d * pw (succ d) U) d U d :=
  linear_row_support _ _ _ _ _ _ _ (linear_in_range _ _ _ _ _ _) degree (le_refl _)

theorem direction_kernel_support (Y G C m Q N d i : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d) :
    let U := volume Q N m
    Γ ⊢[PRAAx] degreeSupport (directionKernel Y G C m Q N (succ d) i)
      (d * pw (succ d) U) d U d := by
  dsimp only [degreeSupport]
  ipra_enter [_hj,live] with [degree] using [subst_volume,subst_directionKernel,subst_slotCount,
    subst_exponentCoefficient,subst_degreeWord,subst_qzero,subst_degreeCounts,totalDegree]
  ipra_scope j sh Δ
  refine degree_support_at _ _ _ _ _ _
    (direction_row_support (sh Y) (sh G) (sh C) (sh m) (sh Q) (sh N) (sh d) (sh i) degree) ?_
  exact .impI (live.wk.impE (direction_kernel_zero _ _ _ _ _ _ _ _ _ degree.wk Prf.hyp0))

#print axioms linear_row_support
#print axioms direction_row_support
#print axioms direction_kernel_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
