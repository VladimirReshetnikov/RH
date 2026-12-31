import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCompressedFactor

/-! # A ramified factor on either side of a good trace order -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixValuation (leftTensor split_tensor split_identity subst_splitImage)
open RationalStarAlgebraTraceForm (stdCol blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {p S T L d i m s e limit : PTm n}

theorem HasSlice.left (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] A.valid)
    (b : Γ ⊢[PRAAx] B.valid) (good : Γ ⊢[PRAAx] B.goodAt p) (unit : A.a = stdCol A.dim zero)
    (fac : Γ ⊢[PRAAx] A.ramifiedFactor p S T L d i zero) : HasSlice Γ (A.tensor B) p := by
  obtain ⟨D,split⟩ := split_of_factor hp unit fac
  have f := split_tensor hp split (split_identity B.dim hp)
  have pos := Common.one_le_mul A.dim B.dim a.andE₁ b.andE₁
  have u := a.andE₂.andE₁.andE₁
  have v := b.andE₂.andE₁.andE₁
  let I := identityMat B.dim
  have prod := fac.andE₂.andE₂
  refine ⟨B,leftTensor S A.dim B.dim,leftTensor T A.dim B.dim,matKron L I one A.dim B.dim B.dim,
    matKron A.a I A.dim one B.dim B.dim,matKron D I one A.dim B.dim B.dim,d,
    tensor_valid a b,b,good,left_regular u v pos fac.andE₁,left_regular u v pos fac.andE₂.andE₁,
    leftTensor_prime _ prod.andE₁,leftTensor_nilpotent _ hp prod.andE₂.andE₁,?_,lifts_right_factor L A.a u v pos⟩
  ipra_rw [one_mul B.dim] at f using [subst_splitImage]
  exact f

theorem HasSlice.right (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] A.valid)
    (b : Γ ⊢[PRAAx] B.valid) (good : Γ ⊢[PRAAx] A.goodAt p) (unit : B.a = stdCol B.dim zero)
    (fac : Γ ⊢[PRAAx] B.ramifiedFactor p S T L d i zero) : HasSlice Γ (A.tensor B) p := by
  obtain ⟨D,split⟩ := split_of_factor hp unit fac
  have f := split_tensor hp (split_identity A.dim hp) split
  have pos := Common.one_le_mul A.dim B.dim a.andE₁ b.andE₁
  have u := a.andE₂.andE₁.andE₁
  have v := b.andE₂.andE₁.andE₁
  let I := identityMat A.dim
  have prod := fac.andE₂.andE₂
  refine ⟨A,blockMetric S A.dim B.dim,blockMetric T A.dim B.dim,matKron I L A.dim A.dim one B.dim,
    matKron I B.a A.dim A.dim B.dim one,matKron I D A.dim A.dim one B.dim,d,
    tensor_valid a b,a,good,block_regular u v pos fac.andE₁,block_regular u v pos fac.andE₂.andE₁,
    block_prime _ prod.andE₁,block_nilpotent _ hp prod.andE₂.andE₁,?_,lifts_left_factor L B.a u v pos⟩
  ipra_rw [Common.mul_one_right A.dim] at f using [subst_splitImage]
  exact f

theorem Tower.binary_slice (base : Tower Γ A limit) (a : PTm n)
    (hp : Γ ⊢[PRAAx] prime two) (small : Γ ⊢[PRAAx] lt two limit) :
    HasSlice Γ ((binary a).tensor A) two := by
  obtain ⟨_,_,_,_,fac⟩ := binary_factor hp (binary_cycles a hp)
  exact HasSlice.left hp (binary_marked a).andE₁ base.valid (base.good hp small) rfl fac

theorem Tower.prime_slice (base : Tower Γ A limit)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e) : HasSlice Γ ((cyclotomic p m s).tensor A) p := by
  have hs := le_congr (.eqRefl _) stride.eqSymm (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)
  have v := cyclotomic_valid hs hp.andE₁ (size.eqTrans (succ_eq_add_one m))
  obtain ⟨_,_,_,_,fac⟩ := cyclotomic_factor hp hm size hs (prime_cycles hp hm size stride)
  exact HasSlice.left hp v base.valid (base.good hp small) rfl fac

#print axioms HasSlice.left
#print axioms HasSlice.right
#print axioms Tower.binary_slice
#print axioms Tower.prime_slice

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
