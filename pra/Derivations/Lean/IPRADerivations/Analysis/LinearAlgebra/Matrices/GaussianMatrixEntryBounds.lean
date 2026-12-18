import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotationTests
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformTermBound

/-! # Gaussian matrix energy from entrywise tolerances

For a matrix of size m by s with every entry bounded by A/B, the
sum of squared moduli times B² is at most smA². Neither dimension
needs to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded qnormSq comparison_of_cleared
  squared_tolerance_represents)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_represents subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalClearedSums (uniform_sum_le)
open RationalConvexSecants (multiply_natural_representation)
open RationalEnergyComparison (rescale_upper)
open RationalFiniteSum (subst_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : PTm 2}
  {z M A B m s i j k J t D a : PTm n}

def columnRadius (M m j A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    bounded (cell (Syn.shift M) (var 0) (Syn.shift j)) (Syn.shift A) (Syn.shift B))

def radius (M m s A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    columnRadius (Syn.shift M) (Syn.shift m) (var 0) (Syn.shift A) (Syn.shift B))

def levelRadius (T : PTm 2) (s J t A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    radius (inst2 T (var 0) (Syn.shift t)) (Syn.shift s) (Syn.shift s) (Syn.shift A) (Syn.shift B))

ipra_subst columnRadius [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_cell]
ipra_subst radius [Syn.shift_subst,Syn.subst_shift,subst_columnRadius]
ipra_subst levelRadius [Syn.shift_subst,Syn.subst_shift,subst_radius,subst_inst2]

theorem radius_at (h : Γ ⊢[PRAAx] radius M m s A B)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] bounded (cell M i j) A B := by
  have col : Γ ⊢[PRAAx] columnRadius M m j A B := by
    ipra_elim h at j with [hj] using [radius,subst_columnRadius]
  ipra_elim col at i with [hi] using [columnRadius,subst_bounded,subst_cell]

theorem norm_of_radius (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (B*B)) (qnormSq z)) (natCode (A*A)) := by
  refine transitive (multiply_monotone _ _ _ (natCode_nonnegative (B*B)) h) ?_
  exact comparison_of_cleared _ _ _ _ _ _ (Common.one_le_mul _ _ hb hb) (le_refl _)
    (multiply_natural_representation _ _ _ _ (squared_tolerance_represents A B hb))
    (natCode_represents _) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))

theorem column_of_radius (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] columnRadius M m j A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (B*B)) (column M m j)) (natCode (m*(A*A))) := by
  apply uniform_sum_le
  ipra_enter [hi] with [hb] using [subst_rationalLE,subst_multiply,subst_natCode,subst_term]
  exact rationalLE_congr (multiply_congr (.eqRefl _) (entry_at _ _ _).eqSymm) (.eqRefl _)
    (norm_of_radius hb (h.allOpen.wk.impE hi))

theorem total_of_radius (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] radius M m s A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (B*B)) (total M m s)) (natCode (s*(m*(A*A)))) := by
  apply uniform_sum_le
  ipra_enter [hj] with [hb] using [subst_rationalLE,subst_multiply,subst_natCode,subst_term]
  exact rationalLE_congr (multiply_congr (.eqRefl _) (column_at _ _ _).eqSymm) (.eqRefl _)
    (column_of_radius hb (h.allOpen.wk.impE hj))

theorem levelBounds_of_radius (hb : Γ ⊢[PRAAx] le one B)
    (room : Γ ⊢[PRAAx] le (D*(s*(s*(A*A)))) (B*B*a))
    (h : Γ ⊢[PRAAx] levelRadius T s J t A B) :
    Γ ⊢[PRAAx] levelBounds T s J t D a := by
  unfold levelBounds
  ipra_enter [hi] with [hb,room] using [subst_rationalLE,subst_multiply,subst_natCode,
    subst_total,subst_inst2]
  exact rescale_upper (Common.one_le_mul _ _ hb hb) room
    (total_of_radius hb (h.allOpen.wk.impE hi))

#print axioms norm_of_radius
#print axioms total_of_radius
#print axioms levelBounds_of_radius

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
