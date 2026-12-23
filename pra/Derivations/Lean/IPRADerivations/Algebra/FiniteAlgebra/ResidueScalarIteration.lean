import IPRADerivations.Algebra.FiniteAlgebra.Monic.ResidueScalar
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws

/-! # Iterating right multiplication on residue vectors

Start at the given vector and multiply by the same factor at every step.
Composition adds the lengths even for a nonassociative multiplication table. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAlgebra (productFold subst_productFold product_fold_zero product_fold_succ
  fold_length_congr productVector subst_productVector)
open HeckeColengthResidueScalar (product_vector_scale_left)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector product_vector_add_left)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j : PTm n}

def residueIter (M P D c t V : PTm n) := productFold (var 1) M P D V t c

ipra_subst residueIter [subst_productFold]

theorem residue_iter_zero (M P D c V : PTm n) :
    Γ ⊢[PRAAx] residueIter M P D c zero V ≐ V :=
  product_fold_zero (var 1) M P D V c

theorem residue_iter_succ (M P D c t V : PTm n) :
    Γ ⊢[PRAAx] residueIter M P D c (succ t) V ≐ productVector M P D (residueIter M P D c t V) c :=
  product_fold_succ (var 1) M P D V t c

theorem residue_iter_add (M P D c a b V : PTm n) :
    Γ ⊢[PRAAx] residueIter M P D c b (residueIter M P D c a V) ≐ residueIter M P D c (a+b) V := by
  ipra_induct b using [subst_residueIter]
  · ipra_rw [add_zero,residue_iter_zero] using [subst_residueIter]
  · ipra_step [ih] using [subst_residueIter]
    ipra_rw [add_succ,residue_iter_succ,residue_iter_succ,ih] using [subst_residueIter,subst_productVector]

theorem residue_iter_split (M P D c V : PTm n) (hji : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] residueIter M P D c (monus i j) (residueIter M P D c j V) ≐ residueIter M P D c i V :=
  (residue_iter_add M P D c j (monus i j) V).eqTrans
    (fold_length_congr (var 1) M P D V c (eq_add_of_le hji).eqSymm)

theorem residue_iter_scale (M P D c t a V : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] residueIter M P D c t (scalarVector M D a V) ≐
      scalarVector M D a (residueIter M P D c t V) := by
  ipra_induct t using [subst_residueIter,subst_scalarVector]
  · ipra_rw [residue_iter_zero,residue_iter_zero] using [subst_scalarVector]
  · ipra_step [ih] with [hM] using [subst_residueIter,subst_scalarVector]
    ipra_rw [residue_iter_succ,residue_iter_succ,ih] using [subst_productVector,subst_scalarVector]
    exact product_vector_scale_left _ _ _ _ _ _ hM

/-- A scalar multiple of the intermediate vector can be moved to the final output. -/
theorem residue_iter_scale_split (M P D c a V : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hji : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] residueIter M P D c (monus i j) (scalarVector M D a (residueIter M P D c j V)) ≐
      scalarVector M D a (residueIter M P D c i V) := by
  ipra_rw [residue_iter_scale _ _ _ _ _ _ _ hM,residue_iter_split M P D c V hji] using [subst_scalarVector]

theorem residue_iter_sum (M P D c t V W : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] residueIter M P D c t (sumVector M D V W) ≐
      sumVector M D (residueIter M P D c t V) (residueIter M P D c t W) := by
  ipra_induct t using [subst_residueIter,subst_sumVector]
  · ipra_rw [residue_iter_zero,residue_iter_zero,residue_iter_zero] using [subst_sumVector]
  · ipra_step [ih] with [hM] using [subst_residueIter,subst_sumVector]
    ipra_rw [residue_iter_succ,residue_iter_succ,residue_iter_succ,ih] using [subst_productVector,subst_sumVector]
    exact product_vector_add_left _ _ _ _ _ _ hM

theorem residue_iter_empty (M P D c t : PTm n) :
    Γ ⊢[PRAAx] residueIter M P D c t (digitRows M D zero) ≐ digitRows M D zero := by
  ipra_induct t using [subst_residueIter,subst_digitRows]
  · exact residue_iter_zero _ _ _ _ _
  · ipra_step [ih] using [subst_residueIter,subst_digitRows]
    ipra_rw [residue_iter_succ,ih] using [subst_productVector]
    exact raw_empty_left _ _ _ _

#print axioms residue_iter_zero
#print axioms residue_iter_succ
#print axioms residue_iter_add
#print axioms residue_iter_split
#print axioms residue_iter_scale
#print axioms residue_iter_scale_split
#print axioms residue_iter_sum
#print axioms residue_iter_empty

end LeanProofs.IPRA.Algebra.FiniteAlgebra
