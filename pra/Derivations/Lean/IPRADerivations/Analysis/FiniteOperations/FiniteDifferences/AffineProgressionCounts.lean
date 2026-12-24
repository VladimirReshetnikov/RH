import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceTable
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ProgressionSignCounts

/-! # Interlaced sign counts for products of affine factors in iPRA

The count reads the nonpositivity bit of the zeroth difference.
By product_zero and product_succ this is the sign test on the product
itself. The difference of two counts is at most the number of factors,
with no restriction on their coefficients or on the spacing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector selector_congr)
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models_open)
open NaturalDistance (absd)
open RowVariation (sign sign_at sampledSum inst2_selector)

def count (A B : ZT 2) (k q r L : PTm 1) : PTm 1 :=
  sampledSum (sign (table A B k k)) q r L

theorem sign_product {Γ : List (Fm PTm 1)} (A B : ZT 2) (k i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (sign (table A B k k)) i (var 0) ≐ selector (D A B k k zero i (var 0)) := by
  rw [sign_at,inst2_selector]
  exact selector_congr (at_position _ _ _ _ _ _)

theorem progressions_at {M : PRAModel} {x : M.V} (A B : ZT 2) (k L : PTm 1) {q r s : PTm 1}
    (hr : le r q ∈ theory M x) (hs : le s q ∈ theory M x) :
    le (absd (count A B k q r L) (count A B k q s L)) k ∈ theory M x := by
  have h := table_differences (M := M) (x := x) A B (q*L) (of_derivation .nil (le_refl k))
  exact h.progressions hr hs (of_derivation .nil (le_refl _))

theorem progressions {Γ : List (Fm PTm 1)} (A B : ZT 2) (k L : PTm 1) {q r s : PTm 1}
    (hr : Γ ⊢[PRAAx] le r q) (hs : Γ ⊢[PRAAx] le s q) :
    Γ ⊢[PRAAx] le (absd (count A B k q r L) (count A B k q s L)) k := by
  suffices h : [] ⊢[PRAAx] le r q ⟶ le s q ⟶
      le (absd (count A B k q r L) (count A B k q s L)) k from (h.ofNil.impE hr).impE hs
  refine pra_of_models_open (fun _ hm => nomatch hm) (.qf ⟨trivial,trivial,trivial⟩) ?_
  intro M e _
  have he : e = ![e 0] := by funext i; fin_cases i; rfl
  rw [he]
  exact fun a b => progressions_at (M := M) (x := e 0) A B k L (q := q) (r := r) (s := s) a b

#print axioms sign_product
#print axioms progressions_at
#print axioms progressions

end LeanProofs.IPRA.Analysis.AffineDifference
