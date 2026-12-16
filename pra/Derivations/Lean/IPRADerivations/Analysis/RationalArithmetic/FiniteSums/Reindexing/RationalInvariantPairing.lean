import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDotBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # The pairing with an invariant family is unchanged by permuting its partner -/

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

def moved (p f : PTm 2) : PTm 2 :=
  inst2 f (inst2 p (var 0) (fstT (var 1))) (sndT (var 1))

theorem moved_at (p f : PTm 2) (i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (moved p f) i (pairT z y) ≐ inst2 f (inst2 p i z) y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z y] (moved p f) ≐ _
  simp only [moved,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair z y,snd_pair z y] using [subst_inst2]

theorem dot_moved (f : PTm 2) (y : PTm n) {p q c : PTm 2} {N x z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z) (inv : Γ ⊢[PRAAx] reindexes c c p N x x z) :
    Γ ⊢[PRAAx] dot c (moved p f) N x (pairT z y) ≐ dot c f N x y := by
  apply Prf.eqSymm
  apply sum_eq perm
  unfold reindexes
  ipra_enter [hi] with [inv] using [subst_reindexes,subst_inst2,subst_pairT]
  exact (dot_at c f _ _ _).eqTrans
    ((multiply_congr (reindex_at inv hi) (moved_at p f _ _ _).eqSymm).eqTrans
      (dot_at c (moved p f) _ _ _).eqSymm)

#print axioms dot_moved

end LeanProofs.IPRA.Analysis.RationalSignedPairing
