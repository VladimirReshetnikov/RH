import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFractionalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedTotal

/-! # A matrix product bound from the total weight in each row

The natural matrix G majorizes the absolute entries of H after
scaling by a common denominator D. When each row of G sums to
at most A times D, multiplication by H increases the uniform
entry bound by a factor of at most A, independently of the
number of columns of H. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra

open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRelativeNormAlgebra (weighted_total)
open RationalGaussianEmbedding (embed subst_embed)
open RationalMatrixFamilies (rowBody row_at)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H G X m b k A D B T i j : PTm n}

def massRow (H G i b A D : PTm n) :=
  le (ap2 (sumF rowBody) b (pairT G i)) (A*D) ⋏
    Fm.all (lt (var 0) (Syn.shift b) ⟶
      bounded (embed (cell (Syn.shift H) (Syn.shift i) (var 0)))
        (cell (Syn.shift G) (Syn.shift i) (var 0)) (Syn.shift D))

def rowMass (H G m b A D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ massRow (Syn.shift H) (Syn.shift G)
    (var 0) (Syn.shift b) (Syn.shift A) (Syn.shift D))

ipra_subst massRow [Syn.shift_subst,Syn.subst_shift,subst_ap2,subst_pairT,PTm.subst_mul,
  subst_bounded,subst_embed,subst_cell]
ipra_subst rowMass [Syn.shift_subst,Syn.subst_shift,subst_massRow]

theorem rowMass_at (h : Γ ⊢[PRAAx] rowMass H G m b A D) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] massRow H G i b A D := by
  ipra_elim h at i with [hi] using [rowMass,subst_massRow]

theorem smallEntries_left_mass_at (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le one D)
    (hh : Γ ⊢[PRAAx] rowMass H G m b A D) (hx : Γ ⊢[PRAAx] smallEntries X b k B T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (embed (cell (matMul H X m b k) i j)) (A*B) T := by
  have row := rowMass_at hh hi
  have pos := Common.one_le_mul _ _ hd ht
  refine bound_congr (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  refine bounded_radius_mono _ (ap2 (sumF rowBody) b (pairT G i)*B) _ _ _ pos ht ?_ ?_
  · exact le_congr (mul_assoc _ _ _).eqSymm (by ipra_ring) (mul_le_mul_right (B*T) row.andE₁)
  refine weighted_total (g := rowBody) (B := B) pos ?_
  ipra_enter [hu] with [hi,hj,hx,hd,ht] using [subst_bounded,subst_inst2,subst_scalarData,
    subst_matrix,subst_smallEntries,subst_pairT,PTm.subst_mul]
  have l := bound_congr (matrix_lookup _ _ _ _ _ hi hu).eqSymm (row_at _ _ _).eqSymm (.eqRefl _)
    (row.andE₂.allOpen.wk.impE hu)
  have r := bound_congr (matrix_lookup _ _ _ _ _ hu hj).eqSymm (.eqRefl _) (.eqRefl _)
    (smallEntries_at hx hu hj)
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hd ht l r)

theorem smallEntries_left_mass (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le one D)
    (hh : Γ ⊢[PRAAx] rowMass H G m b A D) (hx : Γ ⊢[PRAAx] smallEntries X b k B T) :
    Γ ⊢[PRAAx] smallEntries (matMul H X m b k) m k (A*B) T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [ht,hd,hh,hx] using [subst_rowMass,subst_smallEntries,subst_matMul,
    subst_cell,subst_embed,subst_bounded,PTm.subst_mul]
  exact smallEntries_left_mass_at ht hd hh hx hi hj

#print axioms rowMass_at
#print axioms smallEntries_left_mass_at
#print axioms smallEntries_left_mass

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
