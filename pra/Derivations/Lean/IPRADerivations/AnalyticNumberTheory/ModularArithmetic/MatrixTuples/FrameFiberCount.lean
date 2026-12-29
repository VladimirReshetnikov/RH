import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslations
import IPRADerivations.Combinatorics.FiberTranslations
import IPRADerivations.Combinatorics.FiniteQuotients.UniformFiberCardinality

/-! # Fibers of restriction to a frame

When L X = I, translation by b L carries the kernel of U ↦ U X
bijectively onto the fiber over b. Counting all fibers gives the
size of each, even over a composite modulus. For one row this
counts linear forms taking prescribed values on the columns of X. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Algebra.WordTranslations (translate translate_at permutations)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds identifies_sum)
open LeanProofs.IPRA.Combinatorics.UniformFiberCardinality (size_of_counts)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber
  (count subst_count count_at classBody class_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t k X L b : PTm n}

def frameValue : PTm 2 :=
  let a := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  mul (fstT a) (sndT a) (fstT d) (sndT d) (var 0) (sndT (var 1))

def frameFiberCount (p m t k X b : PTm n) :=
  count frameValue (size p m t) (dims p m t k X) b

ipra_subst frameFiberCount [subst_count,subst_size,subst_dims]

theorem frameValue_at (p m t k X U : PTm n) :
    Γ ⊢[PRAAx] inst2 frameValue U (dims p m t k X) ≐ mul p m t k U X := by
  ipra_eval [frameValue,dims,subst_mul]

theorem frameFiberCount_sum (p m t k X b : PTm n) :
    Γ ⊢[PRAAx] frameFiberCount p m t k X b ≐
      ap2 (sumF (classBody frameValue)) (size p m t) (pairT b (dims p m t k X)) :=
  count_at _ _ _ _

theorem frameFiberBit_at (p m t k X b U : PTm n) :
    Γ ⊢[PRAAx] inst2 (classBody frameValue) U (pairT b (dims p m t k X)) ≐
      eqb (mul p m t k U X) b :=
  (class_body_at frameValue _ _ _).eqTrans (Common.congrEqb (frameValue_at _ _ _ _ _ _) (.eqRefl _))

theorem translate_frameFiberBit (U : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hL : Γ ⊢[PRAAx] mul p k t k L X ≐ unit p k) (hb : Γ ⊢[PRAAx] lt b (size p m k)) :
    Γ ⊢[PRAAx] inst2 (classBody frameValue) (perturb p m k t U b L) (pairT b (dims p m t k X)) ≐
      inst2 (classBody frameValue) U (pairT zero (dims p m t k X)) := by
  have h := le_trans Common.one_le_two hp
  have e := (add_comm m k zero b h).eqTrans (add_zero h hb)
  refine (frameFiberBit_at _ _ _ _ _ _ _).eqTrans
    ((Common.congrEqb (perturb_shift U hp hb hL) e.eqSymm).eqTrans ?_)
  exact (eqb_add b h (mul_lt _ _ _ _ _ h) (zero_lt _ _ h)).eqTrans
    (frameFiberBit_at _ _ _ _ _ _ _).eqSymm

theorem frameFiberCount_eq_zero_fiber (hp : Γ ⊢[PRAAx] le two p)
    (hL : Γ ⊢[PRAAx] mul p k t k L X ≐ unit p k) (hb : Γ ⊢[PRAAx] lt b (size p m k)) :
    Γ ⊢[PRAAx] frameFiberCount p m t k X b ≐ frameFiberCount p m t k X zero := by
  have perm : Γ ⊢[PRAAx] embeds (translate false (var 0)) (translate true (var 0))
      (size p m t) (size p m t)
      (pairT (mul p m k t b L) (pairT zero (Algebra.WordTranslations.args p (t*m) zero))) := by
    ipra_rw [size_eq] using [subst_embeds]
    exact permutations _ _ _ _ _ (le_trans Common.one_le_two hp)
  refine (frameFiberCount_sum _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (frameFiberCount_sum _ _ _ _ _ _).eqSymm)
  refine Prf.eqSymm (identifies_sum (.andI perm ?_))
  ipra_enter [_hi] with [hp,hL,hb] using [subst_size,subst_dims,subst_inst2,subst_mul,subst_unit,
    Algebra.WordTranslations.subst_args]
  refine Prf.eqSymm (Prf.eqTrans ?_ (translate_frameFiberBit _ hp hL hb))
  exact congrInst2 _ (translate_at false (var 0) _ _ zero zero _ _) (.eqRefl _)

theorem frame_matrix_fiber_count (hp : Γ ⊢[PRAAx] le two p)
    (hL : Γ ⊢[PRAAx] mul p k t k L X ≐ unit p k) (hb : Γ ⊢[PRAAx] lt b (size p m k)) :
    Γ ⊢[PRAAx] frameFiberCount p m t k X b * size p m k ≐ size p m t := by
  refine Prf.eqSymm ((size_of_counts frameValue (size p m t) (size p m k)
    (dims p m t k X) (frameFiberCount p m t k X b) ?_ ?_).eqTrans (mul_comm _ _))
  · unfold Foundations.BoundedInverse.boundedInto
    ipra_enter [_hi] with [hp] using [subst_size,subst_dims,subst_inst2]
    exact lt_congr (frameValue_at _ _ _ _ _ _).eqSymm (.eqRefl _)
      (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
  ipra_enter [hi] with [hp,hL,hb] using
    [subst_size,subst_dims,subst_count,subst_frameFiberCount,subst_mul,subst_unit]
  exact (frameFiberCount_eq_zero_fiber hp hL hi).eqTrans (frameFiberCount_eq_zero_fiber hp hL hb).eqSymm

theorem row_size (p t : PTm n) : Γ ⊢[PRAAx] size p one t ≐ pw p t :=
  (size_eq _ _ _).eqTrans (congrAp2 powF (Common.mul_one_right _) (.eqRefl _))

theorem frame_fiber_count (hp : Γ ⊢[PRAAx] le two p)
    (hL : Γ ⊢[PRAAx] mul p k t k L X ≐ unit p k) (hb : Γ ⊢[PRAAx] lt b (pw p k)) :
    Γ ⊢[PRAAx] frameFiberCount p one t k X b * pw p k ≐ pw p t :=
  (congrMul (.eqRefl _) (row_size p k).eqSymm).eqTrans
    ((frame_matrix_fiber_count hp hL (lt_congr (.eqRefl _) (row_size p k).eqSymm hb)).eqTrans
      (row_size p t))

#print axioms frameFiberCount_sum
#print axioms frameFiberBit_at
#print axioms frameFiberCount_eq_zero_fiber
#print axioms frame_matrix_fiber_count
#print axioms frame_fiber_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
