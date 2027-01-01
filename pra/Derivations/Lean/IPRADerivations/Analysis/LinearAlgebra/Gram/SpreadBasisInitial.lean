import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisIndependent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRowPrefix

/-! # Initial columns of a pivot frame

The two dictionaries need only supply as many pivots as the requested
width. Read each retained column in its original dictionary, then
transfer independence to any matching rectangular table. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow agreement_at subst_coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (A B v m s : PTm n)

theorem initial_primary_column (j : PTm n) (early : Γ ⊢[PRAAx] lt j (rank A v m))
    (hj : Γ ⊢[PRAAx] lt j (rank (combined A B v m s) v (m+s))) :
    Γ ⊢[PRAAx] lt (position A B v m s j) m :=
  (split_at A v _ m s j (first_block _ _ _ _ _) hj).andE₁.impE early

theorem initial_primary_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i v)
    (early : Γ ⊢[PRAAx] lt j (rank A v m))
    (hj : Γ ⊢[PRAAx] lt j (rank (combined A B v m s) v (m+s))) :
    Γ ⊢[PRAAx] cell (frame A B v m s) i j ≐ cell A i (position A B v m s j) :=
  (original _ _ _ _ _ hi hj).eqTrans
    (first_at _ _ _ _ _ _ _ hi (initial_primary_column A B v m s j early hj))

theorem initial_secondary_column (j : PTm n) (lo : Γ ⊢[PRAAx] le (rank A v m) j)
    (hj : Γ ⊢[PRAAx] lt j (rank (combined A B v m s) v (m+s))) :
    let x := position A B v m s j
    let u := secondary A B v m s j
    Γ ⊢[PRAAx] x ≐ m+u ⋏ lt u s := by
  intro x u
  have lower := (split_at A v _ m s j (first_block _ _ _ _ _) hj).andE₂.impE lo
  have e : Γ ⊢[PRAAx] x ≐ m+u := eq_add_of_le lower
  have hi := lt_congr e (.eqRefl _) (pivot_bounds _ _ _ _ hj)
  exact .andI e (by ipra_le sl hi)

theorem initial_secondary_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i v)
    (lo : Γ ⊢[PRAAx] le (rank A v m) j)
    (hj : Γ ⊢[PRAAx] lt j (rank (combined A B v m s) v (m+s))) :
    Γ ⊢[PRAAx] cell (frame A B v m s) i j ≐ cell B i (secondary A B v m s j) := by
  have e := initial_secondary_column A B v m s j lo hj
  refine (original _ _ _ _ _ hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] cell (combined A B v m s) i (position A B v m s j) ≐ _
  ipra_rw [e.andE₁] using [subst_cell]
  exact second_at _ _ _ _ _ _ _ hi e.andE₂

/-- Read k columns of X by taking k rows of its transpose. This
produces exactly the shape required for comparing computed ranks. -/
private theorem prefix_rank_eq (X Y v N k : PTm n) (sy : Γ ⊢[PRAAx] shape Y v k)
    (fit : Γ ⊢[PRAAx] le k N) (e : Γ ⊢[PRAAx] coefficientAgreement Y X v k) :
    Γ ⊢[PRAAx] rank Y v k ≐ rank (transpose (transpose X v N) k v) v k := by
  refine matching_rank _ _ _ _ sy (transpose_shape _ _ _) ?_
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [fit,e] using [subst_coefficientAgreement,subst_transpose,subst_recode,subst_cell]
  ipra_scope [i,j] sh Δ shifting [X,v,N,k]
  have read := (transpose_lookup (transpose X' v' N') k' v' i j hi hj).eqTrans
    (transpose_lookup X' v' N' j i (lt_of_lt_of_le hj fit) hi)
  exact (agreement_at _ _ _ _ _ _ e hi hj).eqTrans (recode_congr read).eqSymm

theorem independent_prefix (X Y v N k : PTm n) (sx : Γ ⊢[PRAAx] shape X v N)
    (full : Γ ⊢[PRAAx] rank X v N ≐ N) (sy : Γ ⊢[PRAAx] shape Y v k)
    (fit : Γ ⊢[PRAAx] le k N) (e : Γ ⊢[PRAAx] coefficientAgreement Y X v k) :
    Γ ⊢[PRAAx] rank Y v k ≐ k := by
  have d := prefix_rank_eq X X v N N sx (le_refl N) (agree_self X v N)
  exact (prefix_rank_eq X Y v N k sy fit e).eqTrans
    (GaussianRationalFullRowInverse.prefix_rank fit (d.eqSymm.eqTrans full))

theorem initial_frame_rank (Y k : PTm n) (sy : Γ ⊢[PRAAx] shape Y v k)
    (fit : Γ ⊢[PRAAx] le k (rank (combined A B v m s) v (m+s)))
    (e : Γ ⊢[PRAAx] coefficientAgreement Y (frame A B v m s) v k) :
    Γ ⊢[PRAAx] rank Y v k ≐ k := by
  have d := basis (Γ := Γ) _ _ _ (combined_shape A B v m s) _ (.eqRefl _)
  exact independent_prefix (frame A B v m s) Y v _ k d.andE₁ d.andE₂ sy fit e

#print axioms initial_primary_column
#print axioms initial_primary_at
#print axioms initial_secondary_column
#print axioms initial_secondary_at
#print axioms prefix_rank_eq
#print axioms independent_prefix
#print axioms initial_frame_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
