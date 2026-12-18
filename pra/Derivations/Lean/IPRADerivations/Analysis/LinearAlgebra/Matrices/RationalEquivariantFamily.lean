import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEmbeddedMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex

/-! # A common weighted operator in the rows of a projected family -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum matSumCellBody matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalPermutationSum (permutes subst_permutes sum_values)
open RationalSignedPairing (moved moved_at)
open RationalMatrixAverages (factors factors_sum)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open GaussianRationalSyntheticBounds (natCode)

def output (X : PTm 2) : PTm 2 :=
  let mn := fstT (var 1)
  let sx := sndT (var 1)
  mix X (fstT mn) (fstT sx) (sndT mn) (sndT sx) (var 0)

def parameters (M N s x : PTm n) := pairT (pairT M N) (pairT s x)

ipra_subst parameters

theorem output_at (X : PTm 2) (M N s x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (output X) i (parameters M N s x) ≐ mix X M s N x i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,parameters M N s x] (output X) ≐ _
  simp only [output,subst_mix,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [parameters,subst_mix]

theorem mixes_output (X : PTm 2) (M N s x : PTm n) :
    Γ ⊢[PRAAx] mixes X (output X) M s N x (parameters M N s x) := by
  unfold mixes
  ipra_enter [_hi] using [subst_inst2,subst_matEq,subst_pairT,subst_parameters,subst_mix]
  ipra_rw [output_at _ _ _ _ _ _] using [subst_matEq]
  exact matEq_refl _ _ _

def translates (X E c p : PTm 2) (M U s N i x e w z : PTm n) :=
  corresponds (weightedBody rowBody X) (weightedBody c E) p U s N
    (data (pairT M i) x s) (data w e s) (pairT i z)

ipra_subst translates [subst_corresponds,subst_data,subst_pairT]

/-- The isometries are numbered by the sample interval. The group
rows and their translating permutations use the ambient indices. -/
def equivariant (X E c p q V F : PTm 2) (M G s N J x e w z v t : PTm n) :=
  let i := inst2 F (var 0) (Syn.shift t)
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    isMetricIsometry (Syn.shift G) (inst2 V (var 0) (Syn.shift v)) (Syn.shift s) ⋏
    permutes p q (Syn.shift N) (pairT i (Syn.shift z)) ⋏
    translates X E c p (Syn.shift M) (inst2 V (var 0) (Syn.shift v)) (Syn.shift s) (Syn.shift N)
      i (Syn.shift x) (Syn.shift e) (Syn.shift w) (Syn.shift z))

ipra_subst equivariant [Syn.shift_subst,Syn.subst_shift]

theorem equivariant_at {X E c p q V F : PTm 2} {M G s N J x e w z v t i : PTm n}
    (h : Γ ⊢[PRAAx] equivariant X E c p q V F M G s N J x e w z v t) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] isMetricIsometry G (inst2 V i v) s ⋏ permutes p q N (pairT (inst2 F i t) z) ⋏
      translates X E c p M (inst2 V i v) s N (inst2 F i t) x e w z := by
  ipra_elim h at i with [hi] using [equivariant,subst_isMetricIsometry,subst_inst2,
    subst_permutes,subst_pairT,subst_translates]

theorem equivariant_copies {X E c p q V F : PTm 2} {M G s N J x e w z v t : PTm n}
    (h : Γ ⊢[PRAAx] equivariant X E c p q V F M G s N J x e w z v t) :
    Γ ⊢[PRAAx] copies (moved F (output X)) V G (weighted c E N w e s) s J (pairT t (parameters M N s x)) v := by
  unfold copies
  ipra_enter [hi] with [h] using [subst_equivariant,subst_isMetricIsometry,subst_inst2,subst_matMul,
    subst_matEq,subst_pairT,subst_parameters,RationalMatrixAverages.subst_weighted]
  have r := equivariant_at h hi
  refine .andI r.andE₁ ?_
  ipra_rw [moved_at,output_at] using [subst_matEq,subst_inst2]
  exact sum_left r.andE₂.andE₁ r.andE₂.andE₂

#print axioms equivariant_copies

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
