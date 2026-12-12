import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGramCost

/-! Pay both metric diagonals of a generated raw class with a
single computed natural bound. The bound reads only its basis
data, the reference presentation and the prime multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborFiniteGroup (form subst_form)
open SpreadNeighborGramPrice (cost subst_cost paid)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadNeighborTraceFamily.Family (subst_width)
open SpreadNeighborBasisVolume (chain)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (K : Chart) (Z : Family) (t i x : PTm n) :=
  let N := Z.width x*i
  cost (form Z.generated.forms t (pairT i x)) N +
    cost (gram (K.partners Z t i x) (inst1 K.rows x*i) N) N

ipra_subst charge [subst_cost,subst_form,subst_width,subst_gram,subst_partners,subst_inst1]

private theorem self (A N : PTm n) : Γ ⊢[PRAAx] same A A N N := by
  ipra_enter [hi,hj] using [subst_cell]
  exact .eqRefl _

theorem bounds_of_charge (K : Chart) (Z : Family) (t i x C : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x)
    (u : Γ ⊢[PRAAx] chain (inst2 Z.bases t (pairT i x)) (Z.width x*i))
    (a : Γ ⊢[PRAAx] le (K.charge Z t i x) C) :
    Γ ⊢[PRAAx] K.bounds Z t i x C := by
  have d := SpreadNeighborBasisVolume.primal (SpreadNeighborRepeatedColumns.primal i h.andE₁ h.andE₂.andE₁) (applied Z t i x)
  unfold charge at a
  dsimp only at a
  exact .andI u (.andI (paid d (le_trans (le_add_right _ _) a))
    (paid (self (gram (K.partners Z t i x) (inst1 K.rows x*i) (Z.width x*i)) _) (le_trans (le_add_left _ _) a)))

#print axioms bounds_of_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart
