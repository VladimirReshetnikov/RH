import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWidth

/-! The radix cutoff and the off-degree condition are automatic for
the actual direction row in the generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalHorner (qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem extend_radix_pullback (g : Generated M x) (a : FamilyNetwork 1)
    (Y G C m N d i : PTm 1) (F : PTm 2) (J D I P : PTm 1)
    (degree : (totalDegree (degreeCounts (succ d) i (slotCount a.Q N)) (slotCount a.Q N) ≐ d)
      ∈ theory M x)
    (h : a.poweredCoefficient D I (theory M x) P
      (sourcePullback Y G C m a.Q N d i F (sourceWidth d (volume a.Q N m) J))) :
    a.poweredCoefficient D I (theory M x) P (sourcePullback Y G C m a.Q N d i F J) := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hk := close (maximal M x) nil (source_width_le d (volume a.Q N m) J)
  refine extend_powered_pullback g a Y G C m N d i F _ J D I P hk ?_ h
  intro _ _ j hj after
  have ctx := prepend degree (prepend hj (prepend after nil))
  exact close (maximal M x) ctx (source_weight_tail Y G C m a.Q N d i J j
    (item ctx 0) (item ctx 1) (item ctx 2))

theorem direction_dual_entry (Y G C m Q N d i Z t H j : PTm 1)
    (degree : (totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
      ∈ theory M x)
    (symm :
      let U := volume Q N m
      let K := directionKernel Y G C m Q N (succ d) i
      (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x →
        (fstT (exponentCoefficient K (d * pw (succ d) U) j) ≐
         fstT (exponentCoefficient (dividedPrefix Z t (succ d) H (degreeCounts (succ d) j U) U)
           (d*H) i)) ∈ theory M x) :
    let U := volume Q N m
    let K := directionKernel Y G C m Q N (succ d) i
    (pullbackEntry d U K (d * pw (succ d) U) j ≐ dualEntry Z t U d H i j) ∈ theory M x := by
  intro U K
  refine dual_from_symmetry _ _ _ _ _ _ _ _ _ ?_ symm
  intro nz
  have live : neg (exponentCoefficient K (d * pw (succ d) U) j ≐ qzero) ∈ theory M x := nz
  have ctx := prepend degree (prepend live (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx
    (direction_kernel_live Y G C m Q N d i j (item ctx 0) (item ctx 1)).andE₂

#print axioms extend_radix_pullback
#print axioms direction_dual_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
