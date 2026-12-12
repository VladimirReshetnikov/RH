import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAdjugateWord

/-! Contract a computed adjugate word against the actual forward
matrix. The bound and the Kronecker response only use a single gcd
test on the completed determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open GaussianRationalMatrixFiniteSums (scalarData subst_scalarData)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

theorem scaled_sum (F G : PTm 2) (q a d x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      rem (inst2 F (var 0) (Syn.shift x)) (Syn.shift q) ≐
      rem (Syn.shift a*inst2 G (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF F) d x) q ≐ rem (a*ap2 (sumF G) d y) q := by
  ipra_binduct_upto d
  · ipra_rw* [sum_zero,mul_zero]
  · ipra_step [ih,hj] with [hq]
    ipra_rw [sum_succ',sum_succ']
    refine (rem_add_congr (Common.pos_of_two_le hq) ih (h.allOpen.wk2.impE hj)).eqTrans
      (congrAp2 remF ?_ (.eqRefl _))
    unfold Syn.shift
    ipra_ring

theorem scalar (A : System) (C : PTm 3) (m x a i j k : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (dim : Γ ⊢[PRAAx] le m (inst1 A.d x))
    (hk : Γ ⊢[PRAAx] lt k (inst1 A.d x)) (hj : Γ ⊢[PRAAx] lt j m) :
    let M := matrix A C m x
    let d := inst1 A.d x
    let q := inst1 A.q x
    Γ ⊢[PRAAx] rem (digit q (word M d q a i) k*weight A x j k) q ≐
      rem (multiplier M d q a*inst2 summand k (pairT q (scalarData (adjugate M d) M i j))) q := by
  intro M d q
  have p := Common.pos_of_two_le hq
  have u := (congrAp2 remF (read M d q a i k hq hk) (.eqRefl _)).eqTrans (rem_rem' _ p)
  have v := (first A C _ _ _ _ (le_trans Common.one_le_two hq) dim hk hj).andE₂
  refine (rem_mul_congr p u v.eqSymm).eqTrans ?_
  ipra_rw [term_at]
  exact congrAp2 remF (mul_assoc _ _ _) (.eqRefl _)

theorem answer (A : System) (C : PTm 3) (m x a i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (dim : Γ ⊢[PRAAx] le m (inst1 A.d x))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (g : Γ ⊢[PRAAx] good A C m x) :
    let M := matrix A C m x
    let d := inst1 A.d x
    let q := inst1 A.q x
    let v := word M d q a i
    Γ ⊢[PRAAx] rem (Doubled.forward A.T q d (inst1 A.f x) (inst1 A.r x) v (inst1 A.z x) j) q ≐
      rem (a*eqb i j) q := by
  dsimp only
  refine (congrAp2 remF (forward _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (pay a hq (integer_matrix A C m x) (le_trans hi dim) (le_trans hj dim) g))
  apply scaled_sum _ _ _ _ _ _ _ hq
  ipra_enter [hk] with [hq,dim,hj] using [subst_multiplier,subst_matrix,subst_word,subst_bundle,
    subst_inst1,subst_scalarData,subst_adjugate]
  ipra_rw [column]
  exact scalar A C _ _ _ _ _ _ hq dim hk hj

end Cofactor

#print axioms Cofactor.answer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
