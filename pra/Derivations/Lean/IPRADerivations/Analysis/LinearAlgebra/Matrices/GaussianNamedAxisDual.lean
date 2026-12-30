import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedAxisOperator

/-! # Transposing a pair of inverse programs

From an identity H G = I we obtain Gᵀ Hᵀ = I, including for rectangular
matrices. The transposed programs use the same phase tables in reverse
order. This lets a right action use the same inverse convention as a
left action. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedAxisDual

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianNameArithmetic (multiplyF subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_trans subst_crossEquivalent)
open GaussianNameRingLaws (multiply_commutative)
open GaussianNamedAxisOperator (Op ready)
open GaussianNamedCoordinateProjection (selector_at)
open GaussianNamedFiniteProductFamily (regularRows regular_at subst_regularRows)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open GaussianNamedLeftInverse (inverse subst_inverse at_row)
open GaussianNamedLinearForm (nameF address data address_at subst_data)
open GaussianNamedMatrixAction (matrix row column subst_matrix)
open GaussianNamedMatrixFamily (valid subst_valid)
open GaussianNamedRectangle (flip flip_at)
open GaussianRationalLagrangeCardinals (delta_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dual (o : Op) : Op := ⟨o.inverse,o.forward,flip o.row,flip o.column⟩

theorem transpose (g : PR 2) (u : PTm 2) (K N y : PTm n)
    (hg : Γ ⊢[PRAAx] matrix g u K N y) :
    Γ ⊢[PRAAx] matrix g (flip u) N K y := by
  ipra_enter [hj] with [hg] using [subst_matrix,subst_regularRows,subst_pairT]
  exact column _ _ _ _ _ _ hg hj

/-- Swapping the two factors in a dot product preserves its value even
when the name programs use different multiplication clocks. -/
theorem swap_dot (g h : PR 2) (u v : PTm 2) (K x z i : PTm n)
    (hg : Γ ⊢[PRAAx] regularRows g u K x)
    (hh : Γ ⊢[PRAAx] regularRows h v K (pairT i z)) :
    Γ ⊢[PRAAx] crossEquivalent (nameF h g (flip (flip v)) u) (nameF g h u v)
      (data K (pairT i z) x) (data K x (pairT i z)) := by
  apply family_sum_cross (multiplyF g h) (multiplyF h g)
    (address h g (flip (flip v)) u) (address g h u v)
    K (pairT (pairT i z) x) (pairT x (pairT i z))
  unfold GaussianNamedFiniteProductFamilyCongruence.equalRows
  ipra_enter [hk] with [hg,hh] using [subst_regularRows,subst_pairT,subst_inst2,subst_crossEquivalent]
  ipra_scope k sh Δ shifting [i,z]
  have twice := (flip_at (Γ := Δ) (flip v) i' k z').eqTrans (flip_at v k i' z')
  ipra_rw [address_at h g, address_at g h, twice] using [subst_crossEquivalent,subst_multiplyData]
  exact multiply_commutative _ _ _ _ (regular_at _ _ _ _ _ hg hk) (regular_at _ _ _ _ _ hh hk)

theorem inverse_dual (g h : PR 2) (u v : PTm 2) (K N y z : PTm n)
    (hg : Γ ⊢[PRAAx] matrix g u K N y) (hh : Γ ⊢[PRAAx] matrix h v N K z)
    (inv : Γ ⊢[PRAAx] inverse g h u v K N y z) :
    Γ ⊢[PRAAx] inverse h g (flip v) (flip u) K N z y := by
  unfold inverse GaussianNamedRowRecovery.recovers
  ipra_enter [hi,hj] with [hg,hh,inv] using [subst_matrix,subst_inverse,subst_pairT,
    subst_data,subst_inst2,subst_crossEquivalent]
  ipra_scope [i,j] sh Δ shifting [K,N,y,z]
  have invj := at_row g h u v K' N' y' z' j inv hj
  ipra_specialize invj at i as e with [hi] using [GaussianNamedRowRecovery.recovers,
    subst_crossEquivalent,subst_data,subst_inst2,subst_pairT]
  rw [selector_at] at e ⊢
  exact cross_trans _ _ _ _ _ _
    (swap_dot g h (flip u) v K' (pairT i y') z' j
      (column _ _ _ _ _ _ hg hi) (row _ _ _ _ _ _ hh hj))
    (cross_data_congr _ _ _ _ _ _ (.eqRefl _) (delta_symm j i) e)

theorem valid_dual (g h : PR 2) (u v : PTm 2) (m K N y z : PTm n)
    (ok : Γ ⊢[PRAAx] valid g h u v m K N y z) :
    Γ ⊢[PRAAx] valid h g (flip v) (flip u) m K N z y := by
  ipra_enter [ht] with [ok] using [subst_valid,subst_matrix,subst_inverse,subst_entry]
  have phase := GaussianNamedMatrixFamily.at_phase g h u v _ _ _ _ _ _ ok ht
  ipra_rcases phase as ⟨hg,hh,inv,_⟩
  exact .andI (transpose _ _ _ _ _ hh) (.andI (transpose _ _ _ _ _ hg)
    (inverse_dual _ _ _ _ _ _ _ _ hg hh inv))

theorem ready_dual (o : Op) (m N y z : PTm n) (ok : Γ ⊢[PRAAx] ready o m N y z) :
    Γ ⊢[PRAAx] ready (dual o) m N z y :=
  valid_dual o.forward o.inverse o.column o.row m N N y z ok

#print axioms transpose
#print axioms swap_dot
#print axioms inverse_dual
#print axioms valid_dual
#print axioms ready_dual

end LeanProofs.IPRA.Analysis.GaussianNamedAxisDual
