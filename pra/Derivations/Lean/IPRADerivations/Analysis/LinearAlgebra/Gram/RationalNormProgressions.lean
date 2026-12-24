import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormCutoff

/-! # Interlaced counts of integral vectors in a norm cutoff

On each block of width q, choose one point at offset r and one
at offset s. Over any number of blocks the counts differ by at
most twice the dimension of the basis, independently of the
threshold, the step size and the entries of the two columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models)
open NaturalDistance (absd)
open NegativeTranslation (Retained)
open RationalIntegralBlocks (integerBasis integerRect)
open RowVariation (sampledSum)

def normCount (E P Q d t q r L : PTm 1) : PTm 1 :=
  sampledSum (normCutoff E P Q d t) q r L

theorem norm_progressions_at {M : PRAModel} {x : M.V} {E P Q d q r s : PTm 1} (t L : PTm 1)
    (basis : integerBasis E d ∈ theory M x)
    (hp : integerRect P d one ∈ theory M x) (hq : integerRect Q d one ∈ theory M x)
    (hr : le r q ∈ theory M x) (hs : le s q ∈ theory M x) :
    le (absd (normCount E P Q d t q r L) (normCount E P Q d t q s L)) (d+d) ∈ theory M x :=
  (norm_variation t (q*L) basis hp hq).progressions hr hs (of_derivation .nil (le_refl _))

theorem retained_rect {n : ℕ} (P d k : PTm n) : Retained (integerRect P d k) :=
  .all (.imp (.qf trivial) (.all (.qf ⟨trivial,trivial⟩)))

theorem retained_basis {n : ℕ} (E d : PTm n) : Retained (integerBasis E d) :=
  .all (.imp (.qf trivial) (retained_rect _ _ _))

theorem norm_progressions (E P Q d t q r s L : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerRect P d one ⟶
      integerRect Q d one ⟶ le r q ⟶ le s q ⟶
      le (absd (normCount E P Q d t q r L) (normCount E P Q d t q s L)) (d+d)) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial⟩))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact norm_progressions_at (M := M) (x := x) (E := E) (P := P) (Q := Q)
    (d := d) (q := q) (r := r) (s := s) t L

#print axioms norm_progressions_at
#print axioms retained_rect
#print axioms retained_basis
#print axioms norm_progressions

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
