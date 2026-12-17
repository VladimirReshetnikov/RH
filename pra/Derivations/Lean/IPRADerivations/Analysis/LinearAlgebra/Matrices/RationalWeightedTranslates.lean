import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicBudget
import IPRADerivations.Core.EvalTactics

/-! # Integral linear combinations of translated operators

An intertwining matrix transports a weighted sum using the same
weights on both sides. When the local action and weights are integral,
the transported sum is integral. A square frame of full rank therefore
tests a scaled projector from its expansion in translations. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalLocalInversion (scaleMat subst_scaleMat integralRect_scaleMat scaleMat_mul_left
  scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ matSum_at)
open RationalCyclicAction (localMap)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalGreedySubspaceSelection.wellFormedRect_matSum (U : PTm 2) (N y m : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (matSum U N y m) m m := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi,hj] using [subst_matSum,GaussianPolynomialDeterminantTerms.subst_cell,
    RationalNormalForm.subst_wellFormed]
  exact wellFormed_congr (matSum_at U _ _ _ _ _ hi hj) (RationalFiniteSum.sum_well_formed _ _ _)

namespace RationalLocalClearing

private def weightedBody (U : PTm 2) : PTm 2 :=
  let m := fstT (sndT (var 1))
  let w := entry (fstT (var 1)) (var 0)
  scaleMat w (inst2 U (var 0) (sndT (sndT (var 1)))) m m

/-- The sum of the first N matrices of U, scaled by entries of v. -/
def weightedSum (U : PTm 2) (v m N y : PTm n) :=
  matSum (weightedBody U) N (pairT v (pairT m y)) m

def integralWeights (p v N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ integral (Syn.shift p) (entry (Syn.shift v) (var 0)))

ipra_subst weightedSum [subst_matSum]
ipra_subst integralWeights [Syn.shift_subst,Syn.subst_shift,subst_integral,subst_entry]

private theorem weightedBody_at (U : PTm 2) (v m i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody U) i (pairT v (pairT m y)) ≐
      scaleMat (entry v i) (inst2 U i y) m m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT v (pairT m y)] (weightedBody U) ≐ _
  simp only [weightedBody,subst_scaleMat,subst_entry,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_scaleMat,subst_entry,subst_inst2]

theorem weightedSum_zero (U : PTm 2) (v m y : PTm n) :
    Γ ⊢[PRAAx] matEq (weightedSum U v m zero y) (zeroMat m m) m m :=
  matSum_zero _ _ _

theorem weightedSum_succ (U : PTm 2) (v m i y : PTm n) :
    Γ ⊢[PRAAx] matEq (weightedSum U v m (succ i) y)
      (matAdd (weightedSum U v m i y) (scaleMat (entry v i) (inst2 U i y) m m) m m) m m :=
  matEq_trans (matSum_succ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_of_eq (weightedBody_at U v m i y)))

variable {U D : PTm 2} {p H A L m N y z v i : PTm n}

theorem integralWeights_at (h : Γ ⊢[PRAAx] integralWeights p v N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integral p (entry v i) := by
  ipra_elim h at i with [hi] using [integralWeights,subst_integral,subst_entry]

theorem integralTranslates_at (h : Γ ⊢[PRAAx] integralTranslates U D p H L m N y z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul H (inst2 U i y) L m m) (matMul (inst2 D i z) H L L m) L m ⋏
      integralRect p (inst2 D i z) L L := by
  ipra_elim h at i with [hi] using [integralTranslates,subst_matEq,subst_matMul,
    subst_integralRect,subst_inst2]

private theorem weighted_step (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] integral p (entry v i))
    (h : Γ ⊢[PRAAx] matEq (matMul H (inst2 U i y) L m m) (matMul (inst2 D i z) H L L m) L m ⋏
      integralRect p (inst2 D i z) L L)
    (ih : Γ ⊢[PRAAx] matEq (matMul H (weightedSum U v m i y) L m m)
      (matMul (weightedSum D v L i z) H L L m) L m ⋏ integralRect p (weightedSum D v L i z) L L) :
    Γ ⊢[PRAAx] matEq (matMul H (weightedSum U v m (succ i) y) L m m)
      (matMul (weightedSum D v L (succ i) z) H L L m) L m ⋏
      integralRect p (weightedSum D v L (succ i) z) L L := by
  have next := weightedSum_succ (Γ := Γ) D v L i z
  refine .andI ?_ (integralRect_congr_matEq _ _ _ _ _ hp
    (RationalGreedySubspaceSelection.wellFormedRect_matSum _ _ _ _) next
    (integralRect_matAdd _ _ _ _ _ hp ih.andE₂ (integralRect_scaleMat _ _ _ _ _ hp hw h.andE₂)))
  have term := matEq_trans (scaleMat_mul_left (entry v i) H (inst2 U i y) L m m)
    (matEq_trans (scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) h.andE₁)
      (matEq_symm (scaleMat_mul_right (entry v i) (inst2 D i z) H L L m)))
  refine matEq_trans (matMul_congr_right H L m m (weightedSum_succ U v m i y)) ?_
  refine matEq_trans (matMul_add_right _ _ _ _ _ _) ?_
  refine matEq_trans (matAdd_congr_matEq ih.andE₁ term) ?_
  exact matEq_symm (matEq_trans (matMul_congr_left H L L m next) (matMul_add_left _ _ _ _ _ _))

theorem weighted_intertwine (hp : Γ ⊢[PRAAx] prime p)
    (action : Γ ⊢[PRAAx] integralTranslates U D p H L m N y z)
    (weights : Γ ⊢[PRAAx] integralWeights p v N) :
    Γ ⊢[PRAAx] matEq (matMul H (weightedSum U v m N y) L m m)
      (matMul (weightedSum D v L N z) H L L m) L m ⋏ integralRect p (weightedSum D v L N z) L L := by
  ipra_binduct_upto N using [subst_matEq,subst_matMul,subst_weightedSum,subst_integralRect]
  · have e := weightedSum_zero (Γ := Γ) D v L z
    refine .andI ?_ (integralRect_congr_matEq _ _ _ _ _ hp
      (RationalGreedySubspaceSelection.wellFormedRect_matSum _ _ _ _) e (integralRect_zeroMat _ _ _ hp))
    exact matEq_trans (matMul_congr_right H L m m (weightedSum_zero U v m y))
      (matEq_trans (matMul_zero_right L m m H)
        (matEq_symm (matEq_trans (matMul_congr_left H L L m e) (matMul_zero_left L L m H))))
  · ipra_step [ih,hi] with [hp,action,weights] using [subst_prime,subst_integralTranslates,
      subst_integralWeights,subst_matEq,subst_matMul,subst_weightedSum,subst_integralRect]
    exact weighted_step hp (integralWeights_at weights hi) (integralTranslates_at action hi) ih

/-- In local square coordinates every integral combination of the
translations acts integrally. The combination may represent a scaled projector. -/
theorem integral_weighted (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (action : Γ ⊢[PRAAx] integralTranslates U D p H m m N y z)
    (weights : Γ ⊢[PRAAx] integralWeights p v N)
    (eq : Γ ⊢[PRAAx] matEq A (weightedSum U v m N y) m m) :
    Γ ⊢[PRAAx] integralRect p (localMap H A H m m) m m := by
  have h := weighted_intertwine hp action weights
  have e := matEq_trans (matMul_congr_right H m m m eq) h.andE₁
  have inv := right_of_equal_width (.eqRefl m) (left_inverse _ _ _ rank)
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) ?_ h.andE₂
  refine matEq_trans (matMul_congr_left (leftInverse H m m) m m m e) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ m m m inv) (matMul_id_right _ _ _))

#print axioms weighted_intertwine
#print axioms integral_weighted

end RationalLocalClearing

end LeanProofs.IPRA.Analysis
