import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramModels

/-! # Integral entries of the common column transform from bounded rational sums -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalPrimeValuation (ratio)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalNormalForm (wellFormed)
open RationalDeterminantPrimeIntegral (integral integralRow integralMatrix subst_integral subst_integralRow)

variable {M : PRAModel} {x : M.V}

/-- The entry already includes the scaling in the column transformation.
Both the length and the summand program can depend on the two indices. -/
def entryReplay (Ω : Set (Fm PTm 1)) (p y : PTm 1) (k : ZT 1) : Prop :=
  ∃ (f : PTm 2) (N z : PTm 1),
    rationalEq y (multiply (ratio p k.neg k.pos) (RationalFiniteSum.sum f N z)) ∈ Ω ∧
    ∀ s : PTm 1, lt s N ∈ Ω → atLeast p k (inst2 f s z) ∈ Ω

theorem replay_term (p y t : PTm 1) (k : ZT 1) (hp : prime p ∈ theory M x)
    (eq : rationalEq y t ∈ theory M x) (row : atLeast p k t ∈ theory M x) :
    atLeast p k y ∈ theory M x := by
  have ctx := prepend hp (prepend eq (prepend row (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx
    (RationalPrimeSumFloor.floor_of_equal p y t k (item ctx 0) (item ctx 1) (item ctx 2))

theorem replay_integral (gen : Generated M x) (p y : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x) (hy : wellFormed y ∈ theory M x)
    (replay : entryReplay (theory M x) p y k) : integral p y ∈ theory M x := by
  obtain ⟨f,N,z,eq,rows⟩ := replay
  have all : Fm.all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift k.pos,Syn.shift k.neg⟩
        (inst2 f (var 0) (Syn.shift z))) ∈ theory M x := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_atLeast,ZT.subst,subst_inst2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact rows
  have ctx := prepend hp (prepend hy (prepend eq (prepend all
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx (RationalPrimeIntegralTransfer.integral_of_sum_floor f p y N z k
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

/-- One transformation V and one gain k serve the full selected block.
The auxiliary columns have their own integrality obligation. -/
def columnReplay (Ω : Set (Fm PTm 1)) (p D B V m u : PTm 1) (k : ZT 1) : Prop :=
  let P := RationalMatrixProductDeterminant.product
  let A := P (P D B m) V m
  ∀ i j : PTm 1, lt i m ∈ Ω → lt j m ∈ Ω →
    (lt j u ∈ Ω → entryReplay Ω p (cell A i j) k) ∧
    (le u j ∈ Ω → integral p (cell A i j) ∈ Ω)

theorem replay_matrix (gen : Generated M x) (p D B V m u : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x) (rows : columnReplay (theory M x) p D B V m u k) :
    let P := RationalMatrixProductDeterminant.product
    integralMatrix p (P (P D B m) V m) m ∈ theory M x := by
  intro P
  rw [integralMatrix,all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_integralRow,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro i hi
  change lt i m ∈ theory M x at hi
  change integralRow p (P (P D B m) V m) m i ∈ theory M x
  rw [integralRow,all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_integral,subst_cell,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro j hj
  change lt j m ∈ theory M x at hj
  obtain ⟨selected,aux⟩ := rows i j hi hj
  have nil : Uses (theory M x) [] := by simp [Uses]
  have side : lt j u ∈ theory M x ∨ le u j ∈ theory M x :=
    close (maximal M x) nil (lt_or_le j u)
  rcases side with first | last
  · have ctx := prepend hi (prepend hj nil)
    have wf := close (maximal M x) ctx
      (RationalMatrixProductGuard.product_cell_guard (P D B m) V m i j (item ctx 0) (item ctx 1))
    exact replay_integral gen p _ k hp wf (selected first)
  exact aux last

#print axioms replay_term
#print axioms replay_integral
#print axioms replay_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
