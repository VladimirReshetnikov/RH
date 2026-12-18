import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation

/-! # Inverse permutations and rescaling of correlations

Inverting every permutation preserves the sum of correlations.
A scalar multiplying the input vector contributes its square. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open GaussianRationalPermutationSum (inverse_at)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative natCode_congr)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (term sum_ext termwiseEq subst_term)
open RationalNaturalProducts (multiply_shuffle)
open RationalPermutationSum (permutes subst_permutes sum_eq reindexes)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q F : PTm 2} {N K x y z b : PTm n}

def permutations (P Q : PTm 2) (N K z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    permutes P Q (Syn.shift N) (pairT (var 0) (Syn.shift z)))

ipra_subst permutations [subst_permutes,Syn.subst_shift,Syn.shift_subst]

theorem dot_inverse (F : PTm 2) (y : PTm n) (perm : Γ ⊢[PRAAx] permutes P Q N z) :
    Γ ⊢[PRAAx] dot F (moved Q F) N y (pairT z y) ≐ dot F (moved P F) N y (pairT z y) := by
  refine sum_eq perm ?_
  unfold reindexes
  ipra_enter [hi] with [perm] using [subst_permutes,subst_inst2]
  have e := inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₁ hi
  refine (dot_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (dot_at _ _ _ _ _).eqSymm)
  exact (multiply_commutative _ _).eqTrans (multiply_congr
    ((moved_at _ _ _ _ _).eqTrans (congrInst2 _ e (.eqRefl _))) (moved_at _ _ _ _ _).eqSymm)

theorem correlations_inverse (F : PTm 2) (y : PTm n)
    (perm : Γ ⊢[PRAAx] permutations P Q N K z) :
    Γ ⊢[PRAAx] correlations Q F N K z y ≐ correlations P F N K z y := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hg] using [subst_term,subst_rationalEq,subst_args]
  exact rationalEq_of_eq ((correlation_at _ _ _ _ _ _).eqTrans
    ((dot_inverse _ _ (perm.allOpen.wk.impE hg)).eqTrans (correlation_at _ _ _ _ _ _).eqSymm))

theorem dot_scaled_move (P F : PTm 2) (N z c y : PTm n) :
    Γ ⊢[PRAAx] dot (scaledBody F) (moved P (scaledBody F)) N (pairT c y) (pairT z (pairT c y)) ≐
      multiply (multiply c c) (dot F (moved P F) N y (pairT z y)) := by
  refine Prf.eqTrans (sum_ext _ _ _ _ _ ?_) (sum_homogeneous _ _ _ _)
  unfold termwiseEq term
  ipra_enter [_hi] using [subst_inst2,subst_rationalEq,RationalArithmetic.subst_multiply]
  refine rationalEq_of_eq ((dot_at _ _ _ _ _).eqTrans ?_)
  refine (multiply_congr (scaled_term _ _ _ _) ((moved_at _ _ _ _ _).eqTrans (scaled_term _ _ _ _))).eqTrans ?_
  refine (multiply_shuffle _ _ _ _).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) ((multiply_congr (.eqRefl _) (moved_at _ _ _ _ _).eqSymm).eqTrans
    (dot_at _ _ _ _ _).eqSymm)

theorem correlations_scale (P F : PTm 2) (N K z c y : PTm n) :
    Γ ⊢[PRAAx] correlations P (scaledBody F) N K z (pairT c y) ≐
      multiply (multiply c c) (correlations P F N K z y) := by
  refine Prf.eqTrans (sum_ext _ _ _ _ _ ?_) (sum_homogeneous _ _ _ _)
  unfold termwiseEq
  ipra_enter [_hg] using [subst_term,subst_rationalEq,subst_args,RationalArithmetic.subst_multiply]
  exact rationalEq_of_eq ((correlation_at _ _ _ _ _ _).eqTrans ((dot_scaled_move _ _ _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (correlation_at _ _ _ _ _ _).eqSymm).eqTrans (scaled_term _ _ _ _).eqSymm)))

theorem scaled_inverse_bound (s : PTm n)
    (perm : Γ ⊢[PRAAx] permutations P Q N K z)
    (bound : Γ ⊢[PRAAx] rationalLE (correlations P F N K z y) (natCode (K*b))) :
    Γ ⊢[PRAAx] rationalLE (correlations Q (scaledBody F) N K z (pairT (natCode s) y))
      (natCode (K*(b*(s*s)))) := by
  refine rationalLE_congr ?_ ?_ (multiply_monotone _ _ _ (natCode_nonnegative (s*s)) bound)
  · exact (multiply_congr (natCode_multiply _ _).eqSymm (correlations_inverse _ _ perm).eqSymm).eqTrans
      (correlations_scale _ _ _ _ _ _ _).eqSymm
  · exact (natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring))

#print axioms correlations_inverse
#print axioms correlations_scale
#print axioms scaled_inverse_bound

end LeanProofs.IPRA.Analysis.RationalSignedPairing
