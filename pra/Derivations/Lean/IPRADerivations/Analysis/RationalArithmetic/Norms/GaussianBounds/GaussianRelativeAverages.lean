import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedSlice

/-! # Relative error bounds on a list of finite averages

A parameter table t chooses the input for each finite sum.
The common denominator L can be chosen independently of the
number of rotations. Each summand may have its own weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianEuclideanDistanceName (fraction_represents)
open GaussianFiniteSumSquaredNorm (twiceBound)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnormSq squaredTolerance comparison_of_cleared subst_qnormSq
  subst_squaredTolerance)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (rationalLE_of_add_nonneg)
open RationalSignedInteger (natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q g t f : PTm 2} {M N x L y a B T : PTm n}

def slice (P Q g : PTm 2) (M x L y a : PTm n) :=
  (a ≐ sum (qmul P Q) M x) ⋏ pieces P Q g M x L y ⋏ le (two*(two*ap2 (sumF g) M x)) L

def slices (f P Q g t : PTm 2) (N M x L y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    slice P Q g (Syn.shift M) (inst2 t (var 0) (Syn.shift x)) (Syn.shift L) (Syn.shift y)
      (inst2 f (var 0) (Syn.shift x)))

ipra_subst slice [subst_sum,subst_pieces,PTm.subst_mul,subst_ap2,InductTactics.subst_two]
ipra_subst slices [Syn.shift_subst,Syn.subst_shift,subst_slice,subst_inst2]

theorem tolerance_nonneg (B : PTm n) (ht : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] rationalLE scalarZero (squaredTolerance B T) :=
  comparison_of_cleared _ _ _ _ _ _ (le_refl one) (Common.one_le_mul _ _ ht ht)
    (natCode_represents zero) (fraction_represents (B*B) (T*T) (Common.one_le_mul _ _ ht ht))
    (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))

theorem slice_with_tolerance (B : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hl : Γ ⊢[PRAAx] le one L) (h : Γ ⊢[PRAAx] slice P Q g M x L y a) :
    Γ ⊢[PRAAx] rationalLE (add (qnormSq a) (qnormSq a)) (add (qnormSq y) (squaredTolerance B T)) := by
  have e := (qnormSq_congr h.andE₁).eqSymm
  have br := slice_bound hl h.andE₂.andE₁ h.andE₂.andE₂
  exact transitive (rationalLE_congr (add_congr e e) (.eqRefl _) br)
    (rationalLE_of_add_nonneg (tolerance_nonneg B ht) (rationalEq_refl _))

theorem twice_of_slices (B : PTm n) (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] slices f P Q g t N M x L y) :
    Γ ⊢[PRAAx] twiceBound f N x (add (qnormSq y) (squaredTolerance B T)) := by
  unfold twiceBound
  ipra_enter [hi] with [ht,hl] using [subst_inst2,subst_add,subst_qnormSq,
    subst_squaredTolerance,subst_rationalLE]
  exact slice_with_tolerance _ ht hl (h.allOpen.wk.impE hi)

#print axioms tolerance_nonneg
#print axioms slice_with_tolerance
#print axioms twice_of_slices

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
