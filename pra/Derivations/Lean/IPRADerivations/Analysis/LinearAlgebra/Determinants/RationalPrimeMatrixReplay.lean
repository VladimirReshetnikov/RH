import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductGuard
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! # Integral entries of the common column transform from bounded rational sums -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated all_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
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
  ipra_derive [hp,eq,row]
  exact RationalPrimeSumFloor.floor_of_equal p y t k hp eq row

theorem all_terms (gen : Generated M x) (f : PTm 2) (p N z : PTm 1) (k : ZT 1)
    (rows : ∀ i : PTm 1, lt i N ∈ theory M x → atLeast p k (inst2 f i z) ∈ theory M x) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift k.pos,Syn.shift k.neg⟩
        (inst2 f (var 0) (Syn.shift z))) ∈ theory M x := by
  rw [all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_atLeast,ZT.subst,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact rows

theorem replay_integral (gen : Generated M x) (p y : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x) (hy : wellFormed y ∈ theory M x)
    (replay : entryReplay (theory M x) p y k) : integral p y ∈ theory M x := by
  obtain ⟨f,N,z,eq,rows⟩ := replay
  have all := all_terms gen f p N z k rows
  ipra_derive [hp,hy,eq,all]
  exact RationalPrimeIntegralTransfer.integral_of_sum_floor f p y N z k hp hy eq all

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
  have side : lt j u ∈ theory M x ∨ le u j ∈ theory M x := by
    change (lt j u ⋎ le u j) ∈ theory M x
    ipra_derive []
    exact lt_or_le j u
  rcases side with first | last
  · refine replay_integral gen p _ k hp ?_ (selected first)
    ipra_derive [hi,hj]
    exact RationalMatrixProductGuard.product_cell_guard (P D B m) V m i j hi hj
  exact aux last

#print axioms replay_term
#print axioms all_terms
#print axioms replay_integral
#print axioms replay_matrix

end LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay
