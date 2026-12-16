import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing

/-! # Pairing against the sum over a family of permutations -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open RationalFiniteSum (term sum termwiseEq sum_ext subst_term subst_sum)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalSyntheticBounds (natCode)
open RationalEnergyComparison (paired_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalPermutationSum (permutes subst_permutes reindexes subst_reindexes reindex_at sum_eq)
open RationalAlgebra (add_congr multiply_add multiply_commutative)
open RationalArithmetic (add)
open RationalSumAdditivity (added_term sum_additive)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalDivision (multiply_zero_left multiply_zero_right multiply_one_left add_rationalEq_congr
  rationalEq_recode rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalSyntheticBounds (natCode_congr subst_natCode)
open RationalNaturalProducts (multiply_split_nat multiply_interchange)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse


def orbitTerm (p f : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let z := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  inst2 f (inst2 p i (pairT (var 0) z)) y

def total (p f : PTm 2) : PTm 2 :=
  sum (orbitTerm p f) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def args (k z y : PTm n) := pairT k (pairT z y)

ipra_subst args

theorem orbit_at (p f : PTm 2) (i j z y : PTm n) :
    Γ ⊢[PRAAx] term (orbitTerm p f) j (pairT i (pairT z y)) ≐
      inst2 (moved p f) i (pairT (pairT j z) y) := by
  refine Prf.eqTrans ?_ (moved_at p f _ _ _).eqSymm
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (pairT z y)] (orbitTerm p f) ≐ _
  simp only [orbitTerm,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_pairT,subst_inst2]

theorem total_at (p f : PTm 2) (k i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (total p f) i (args k z y) ≐
      sum (orbitTerm p f) k (pairT i (pairT z y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,args k z y] (total p f) ≐ _
  simp only [total,subst_sum,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [args,subst_pairT,subst_sum]

theorem total_succ (p f : PTm 2) (k i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (total p f) i (args (succ k) z y) ≐
      add (inst2 (total p f) i (args k z y)) (inst2 (moved p f) i (pairT (pairT k z) y)) :=
  (total_at _ _ _ _ _ _).eqTrans ((RationalFiniteSum.sum_succ _ _ _).eqTrans
    (add_congr (total_at _ _ _ _ _ _).eqSymm (orbit_at _ _ _ _ _ _)))

theorem dot_succ (c p f : PTm 2) (N k x y z : PTm n) :
    Γ ⊢[PRAAx] dot c (total p f) N x (args (succ k) z y) ≐
      add (dot c (total p f) N x (args k z y)) (dot c (moved p f) N x (pairT (pairT k z) y)) := by
  refine Prf.eqTrans ?_ (sum_additive _ _ _ _ _)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT,subst_args]
  apply rationalEq_of_eq
  refine (dot_at _ _ _ _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl _) (total_succ _ _ _ _ _ _)).eqTrans ?_
  refine (multiply_add _ _ _).eqTrans ?_
  exact (add_congr (dot_at _ _ _ _ _).eqSymm (dot_at _ _ _ _ _).eqSymm).eqTrans
    (added_term _ _ _ _ _).eqSymm

#print axioms dot_succ

theorem dot_zero (c p f : PTm 2) (N x y z : PTm n) :
    Γ ⊢[PRAAx] dot c (total p f) N x (args zero z y) ≐
      multiply (natCode zero) (dot c f N x y) := by
  refine Prf.eqTrans ?_ ((sum_homogeneous (dotBody c f) N (natCode zero) (pairT x y)))
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT,subst_args,subst_natCode]
  apply rationalEq_of_eq
  refine (dot_at _ _ _ _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl _) ((total_at _ _ _ _ _ _).eqTrans (sum_zero_eq_scalarZero _ _))).eqTrans ?_
  exact (multiply_zero_right _).eqTrans ((multiply_zero_left _).eqSymm.eqTrans
    (scaled_term _ _ _ _).eqSymm)

def invariant (p q c : PTm 2) (N K x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    permutes p q (Syn.shift N) (pairT (var 0) (Syn.shift z)) ⋏
    reindexes c c p (Syn.shift N) (Syn.shift x) (Syn.shift x) (pairT (var 0) (Syn.shift z)))

ipra_subst invariant [Syn.shift_subst,Syn.subst_shift]

theorem invariant_at {p q c : PTm 2} {N K x z j : PTm n}
    (h : Γ ⊢[PRAAx] invariant p q c N K x z) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] permutes p q N (pairT j z) ⋏ reindexes c c p N x x (pairT j z) := by
  ipra_elim h at j with [hj] using [invariant,subst_permutes,subst_reindexes,subst_pairT]

theorem scale_succ (k X : PTm n) :
    Γ ⊢[PRAAx] add (multiply (natCode k) X) X ≐ multiply (natCode (succ k)) X := by
  apply Prf.eqSymm
  refine (multiply_congr (natCode_congr (succ_eq_add_one k)) (.eqRefl _)).eqTrans ?_
  refine (multiply_split_nat _ _ _).eqTrans ?_
  exact (add_congr (.eqRefl _) (multiply_one_left _)).eqTrans
    (add_rationalEq_congr (rationalEq_refl _) (rationalEq_recode _))

theorem dot_total (f : PTm 2) (y : PTm n) {p q c : PTm 2} {N K x z : PTm n}
    (h : Γ ⊢[PRAAx] invariant p q c N K x z) (j : PTm n) :
    Γ ⊢[PRAAx] le j K ⟶ dot c (total p f) N x (args j z y) ≐
      multiply (natCode j) (dot c f N x y) := by
  ipra_binduct j using [subst_dot,subst_args,subst_multiply,subst_natCode]
  · exact .impI (dot_zero _ _ _ _ _ _ _)
  · ipra_step [ih] with [h] using [subst_invariant,subst_dot,subst_args,subst_multiply,subst_natCode]
    refine .impI ?_
    have pair := invariant_at (j := var 0) h.wk Prf.hyp0
    refine (dot_succ _ _ _ _ _ _ _ _).eqTrans ?_
    exact (add_congr (ih.wk.impE (le_of_lt Prf.hyp0))
      (dot_moved _ _ pair.andE₁ pair.andE₂)).eqTrans (scale_succ _ _)

#print axioms dot_total

end LeanProofs.IPRA.Analysis.RationalSignedPairing
