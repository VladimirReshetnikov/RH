import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetZero

/-! A support bound and the symmetry of divided powers on degree d
discharge each monomial comparison for the series substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open GaussianRationalHorner (qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem dual_from_symmetry (Z t U d H i j K L : PTm 1)
    (support : (exponentCoefficient K L j ≐ qzero) ∉ theory M x →
      (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x)
    (symm : (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x →
      (fstT (exponentCoefficient K L j) ≐
        fstT (exponentCoefficient (dividedPrefix Z t (succ d) H (degreeCounts (succ d) j U) U)
          (d*H) i)) ∈ theory M x) :
    (pullbackEntry d U K L j ≐ dualEntry Z t U d H i j) ∈ theory M x := by
  by_cases onDegree : (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x
  · have ctx := prepend onDegree (prepend (symm onDegree)
      (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (dual_entry_of_divided _ _ _ _ _ _ _ _ _
      (item ctx 0) (item ctx 1))
  · have off : neg (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x := onDegree
    have z : (exponentCoefficient K L j ≐ qzero) ∈ theory M x := by
      by_contra nz
      exact onDegree (support nz)
    have ctx := prepend off (prepend z (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (dual_entry_off_degree _ _ _ _ _ _ _ _ _
      (item ctx 0) (item ctx 1))

#print axioms dual_from_symmetry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
