import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDualCoordinates

/-! Bilinear equations on a coefficient basis starting with 1.
The leading f·m coordinates are ordered by coefficient, then
by vector. On each of m orthogonal summands the coefficient
of a basis product is read as a signed integer pair. When
the first factor is 1 the product is known. The remaining
entries, including all cross terms with the rest of the
lattice, can be given separately. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

/-- The programs read coefficient ℓ at a pair of indices and external datum z.
Only products eₐeᵦ with 0 < a ≤ b < f are read from the first program. -/
structure Structure where
  product : PTm 3
  extra : PTm 3

def constant (A : Structure) (ℓ a b z : PTm n) :=
  sel (eqb a zero) (pairT (eqb ℓ b) zero) (inst3 A.product ℓ (pairT a b) z)

def summand (A : Structure) (m ℓ i j z : PTm n) :=
  sel (eqb (rem i m) (rem j m)) (constant A ℓ (quo i m) (quo j m) z) (pairT zero zero)

def upper (A : Structure) (m f ℓ i j z : PTm n) :=
  sel (eqb (monus (succ j) (f*m)) zero) (summand A m ℓ i j z) (inst3 A.extra ℓ (pairT i j) z)

def entry (A : Structure) (m f ℓ i j z : PTm n) :=
  factor (sel (eqb (monus i j) zero) (upper A m f ℓ i j z) (upper A m f ℓ j i z))

ipra_subst constant [sel]
ipra_subst summand [sel,subst_constant]
ipra_subst upper [sel,subst_summand]
ipra_subst entry [sel,subst_factor,subst_upper]

theorem ascending (A : Structure) (m f ℓ i j z : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ factor (upper A m f ℓ i j z) := by
  unfold entry
  ipra_rw [sel_one (eqb_of_eq h)] using [subst_factor]

theorem descending (A : Structure) (m f ℓ i j z : PTm n) (h : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ factor (upper A m f ℓ j i z) := by
  have ne : Γ ⊢[PRAAx] neg (monus i j ≐ zero) := .impI (le_lt_absurd _ Prf.hyp0 h.wk)
  unfold entry
  ipra_rw [sel_zero (eqb_of_ne ne)] using [subst_factor]

theorem swap (A : Structure) (m f ℓ i j z : PTm n) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ entry A m f ℓ j i z := by
  ipra_rcases lt_or_le i j as h | h
  · exact (ascending A _ _ _ _ _ _ (le_of_lt h)).eqTrans (descending A _ _ _ _ _ _ h).eqSymm
  ipra_rcases lt_or_le j i as k | k with [h]
  · exact (descending A _ _ _ _ _ _ k).eqTrans (ascending A _ _ _ _ _ _ h).eqSymm
  ipra_rw [le_antisymm k h] using [subst_entry]

theorem integer_entry (A : Structure) (m f ℓ i j z : PTm n) :
    Γ ⊢[PRAAx] integer (entry A m f ℓ i j z) :=
  SpreadNeighborDiscriminantScalar.integer_signed _ _

theorem leading (A : Structure) (m f ℓ i j z : PTm n) (h : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] upper A m f ℓ i j z ≐ summand A m ℓ i j z :=
  sel_one (eqb_of_eq h)

#print axioms swap
#print axioms integer_entry

end Regular

#print axioms Regular.leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
