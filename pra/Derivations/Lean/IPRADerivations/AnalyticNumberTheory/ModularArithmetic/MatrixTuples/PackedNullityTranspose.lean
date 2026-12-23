import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelSpan
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Foundations.FilteredInverse

/-! # The nullity of a transpose over a prime field

The coordinates in a maximal kernel frame enumerate the vectors in the
kernel exactly once. Comparing this enumeration for A and Aᵀ recovers
the difference in dimensions, including for empty rectangles. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank retractsVia rank_eq_via keepsAll rank_of_all one_kept)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteFiberGrouping (sg_eqb)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m l k A X V : PTm n}

theorem kernelCount_rank (p m l d A : PTm n) :
    Γ ⊢[PRAAx] kernelCount p m l d A ≐ rank kernelTest (size p l d) (dims p m l d A) := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_dims]
  rw [inst2_sgB]
  ipra_scope i sh Δ shifting [p,m,l,d,A]
  have e := kernelTest_at (Γ := Δ) p' m' l' d' A' i
  exact e.eqTrans ((Common.congrSg e).eqTrans (sg_eqb _ _)).eqSymm

theorem kernelTest_of_mul {d : PTm n} (h : Γ ⊢[PRAAx] mul p m l d A X ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 kernelTest X (dims p m l d A) ≐ zero) := by
  have e := (kernelTest_at _ _ _ _ _ _).eqTrans (eqb_of_eq h)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem mul_of_kernelTest {d : PTm n}
    (h : Γ ⊢[PRAAx] neg (inst2 kernelTest X (dims p m l d A) ≐ zero)) :
    Γ ⊢[PRAAx] mul p m l d A X ≐ zero :=
  eq_of_eqb_ne (.impI (h.wk.impE ((kernelTest_at _ _ _ _ _ _).eqTrans .hyp0)))

theorem kernel_coordinates (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] maximalKernel p m l k A V) :
    Γ ⊢[PRAAx] retractsVia kernelTest one leftProduct leftProduct (size p l one) (size p k one)
      (dims p m l one A) zero (dims p k l one (frameInverse p l k V)) (dims p l k one V) := by
  unfold retractsVia
  ipra_enter [hi,ok] with [hp,h] using [subst_maximalKernel,subst_size,subst_dims,subst_frameInverse]
  have killed := mul_of_kernelTest ok
  ipra_rw [leftProduct_at] using [subst_inst2]
  exact .andI (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁))
    (.andI (one_kept _ _) ((leftProduct_at _ _ _ _ _ _).eqTrans (maximalKernel_spans hp h hi killed)))

theorem kernel_enumerates (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] kernelFrame p m l k A V) :
    Γ ⊢[PRAAx] retractsVia one kernelTest leftProduct leftProduct (size p k one) (size p l one)
      zero (dims p m l one A) (dims p l k one V) (dims p k l one (frameInverse p l k V)) := by
  unfold retractsVia
  ipra_enter [hi,_ok] with [hp,h] using [subst_kernelFrame,subst_size,subst_dims,subst_frameInverse]
  have u := le_trans Common.one_le_two hp
  have g := (frameInverse_spec h.andE₂.andE₁).andE₂
  ipra_rw [leftProduct_at] using [subst_inst2]
  refine .andI (mul_lt _ _ _ _ _ u) (.andI ?_ ((leftProduct_at _ _ _ _ _ _).eqTrans
    (frame_recovers hp g hi)))
  exact kernelTest_of_mul ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
    ((mul_eq _ _ _ _ h.andE₂.andE₂ (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ u)))

theorem kernelCount_of_maximal (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] maximalKernel p m l k A V) :
    Γ ⊢[PRAAx] kernelCount p m l one A ≐ pw p k := by
  have all : Γ ⊢[PRAAx] keepsAll one (size p k one) zero := by
    unfold keepsAll
    ipra_enter [_hi] using [subst_size]
    exact one_kept _ _
  exact (kernelCount_rank _ _ _ _ _).eqTrans
    ((rank_eq_via (kernel_coordinates hp h) (kernel_enumerates hp.andE₁ h.andE₁)).eqTrans
      ((rank_of_all all (le_refl _)).eqTrans (pw_one _)))

theorem kernelCount_nullity (m l A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] kernelCount p m l one A ≐ pw p (nullity p m l A) :=
  kernelCount_of_maximal hp (nullity_spec _ _ _ hp.andE₁)

theorem nullity_transpose (l h A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nullity p l (l+h) (transpose p (l+h) l A) ≐ nullity p (l+h) l A + h := by
  apply WeightedMangoldt.pw_inj_exp hp.andE₁
  exact (kernelCount_nullity _ _ _ hp).eqSymm.eqTrans ((kernelCount_transpose _ _ _ _ hp).eqTrans
    ((congrMul (pw_one _) (kernelCount_nullity _ _ _ hp)).eqTrans
      ((mul_comm _ _).eqTrans (pw_add _ _ _).eqSymm)))

#print axioms kernelCount_nullity
#print axioms nullity_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
