import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedLinearForm
import IPRADerivations.Analysis.Names.Arithmetic.GaussianConstantName
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm
import IPRADerivations.Core.LogicTactics

/-! # Projection of a named vector by a row of the identity matrix

Every off-diagonal term vanishes at each observation. The remaining
term uses the clock of the finite sum, so comparison with the original
coordinate also needs regularity of the selected name. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedCoordinateProjection

open_ipra

open GaussianConstantName (constantF constant_regular)
open GaussianEuclideanDistanceName (subst_pointCN)
open GaussianFastValueCut (exponent subst_exponent)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData multiply_fast multiply_canonical)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_data_congr diagonal_to_cross point_at_later)
open GaussianNameRingLaws (constant_zero_multiply_at constant_one_cross multiply_unit_left oneF)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteSumFamily (body term_at sample_at)
open GaussianNamedLinearForm (nameF data subst_data address address_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalReciprocal (qone)
open GaussianRationalSingleTerm (othersZero sum_single)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selector : PTm 2 := delta (var 1) (var 0)

theorem selector_at (i k : PTm n) : inst2 selector i k = delta k i := by
  simp only [inst2,selector,subst_delta,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem regular (N k : PTm n) : Γ ⊢[PRAAx] regularRows constantF selector N k := by
  ipra_enter [_hi]
  exact constant_regular _

private theorem read (f : PR 2) (t : PTm 2) (x k i p : PTm n) :
    Γ ⊢[PRAAx] inst2 (body (multiplyF constantF f) (address f constantF t selector)) i
      (pairT p (pairT x k)) ≐ ap2 (multiplyF constantF f) p
        (multiplyData constantF f (delta k i) (inst2 t i x)) := by
  rw [← selector_at i k]
  exact (term_at (multiplyF constantF f) (address f constantF t selector) i p (pairT x k)).eqTrans
    (congrAp2 _ (.eqRefl p) (address_at f constantF t selector i x k))

/-- The selected product is read at the common clock of all summands. -/
theorem sample (f : PR 2) (t : PTm 2) (N x k p : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] ap2 (nameF f constantF t selector) p (data N x k) ≐
      ap2 (multiplyF constantF f) (exponent N p) (multiplyData constantF f (delta k k) (inst2 t k x)) := by
  have atK := read (Γ := Γ) f t x k k (exponent N p)
  refine (sample_at (multiplyF constantF f) (address f constantF t selector) p N (pairT x k)).eqTrans
    (Prf.eqTrans ?_ atK)
  refine sum_single _ N k (pairT (exponent N p) (pairT x k)) hk ?_
    (canonical_congr atK (multiply_canonical constantF f _ _ _))
  unfold othersZero
  ipra_enter [_hi,hne] using [subst_pairT,subst_exponent]
  ipra_scope i sh Δ shifting [N,x,k,p]
  exact (read f t x' k' i (exponent N' p')).eqTrans
    (constant_zero_multiply_at f _ _ _ (delta_unequal k' i (Order.ne_symm hne)))

theorem project (f : PR 2) (t : PTm 2) (N x k : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f constantF t selector) f (data N x k) (inst2 t k x) := by
  have coord := regular_at f t N x k hf hk
  have prod := multiply_fast constantF f (delta k k) _ (constant_regular _) coord
  have unit : Γ ⊢[PRAAx] crossEquivalent constantF oneF (delta k k) x :=
    cross_data_congr constantF oneF qone _ x x (delta_equal k k (.eqRefl k)).eqSymm (.eqRefl x)
      (constant_one_cross x)
  refine cross_trans _ _ _ _ _ _ ?_
    (multiply_unit_left constantF f _ _ x (constant_regular _) coord unit)
  refine diagonal_to_cross _ _ _ _ (GaussianNamedLinearForm.regular _ _ _ _ _ _ _ hf (regular N k)) prod ?_
  ipra_enter with [hk,prod] using [subst_data,subst_multiplyData,subst_pointCN,subst_delta,subst_inst2]
  ipra_scope p sh Δ shifting [N,x,k]
  exact distance_congr (sample f t N' x' k' p hk).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (point_at_later _ _ p (exponent N' p) prod (le_add_right _ _))

#print axioms selector_at
#print axioms regular
#print axioms sample
#print axioms project

end LeanProofs.IPRA.Analysis.GaussianNamedCoordinateProjection
