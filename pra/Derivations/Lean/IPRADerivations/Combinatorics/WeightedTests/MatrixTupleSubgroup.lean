import IPRADerivations.Combinatorics.PermutationFilter
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePaths
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation

/-! # Subgroups defined by entries fixed to the identity

The transitive pattern gives closure under products. Left
multiplication is a permutation on the finite ambient tuple ranks,
so its restriction to the filter is also closed under division. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (preserves reflects)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M : PTm 3} {q d f z g h i j l : PTm n}

private theorem product_field (hq : Γ ⊢[PRAAx] le two q)
    (p : Γ ⊢[PRAAx] pattern M d z)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 (filter M) h (params q d f z) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] field M q d z (translate false q d f (code q d f g) (code q d f h)) l i j ≐
      field M q d z (origin q d f) l i j := by
  unfold field
  ipra_cases (pattern_at p hi hj) as [free,locked] with [hq,a,b,hl,hi,hj]
  · ipra_rw [free,zero_mul,zero_mul]
  · refine congrMul (.eqRefl _) ?_
    ipra_rw [translate_get false _ _ _ (le_trans Common.one_le_two hq) hl,origin_get _ hq hl]
      using [subst_digit]
    exact product_fixed hq a b hl hi hj locked.andE₁ locked.andE₂

theorem filter_mul (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f))
    (p : Γ ⊢[PRAAx] pattern M d z)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 (filter M) h (params q d f z) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (filter M) (move false q d f g h) (params q d f z) ≐ zero) := by
  apply filter_of_agrees
  ipra_rw [code_move false hq hg hh] using [subst_agrees]
  unfold agrees slot row
  ipra_enter [hl,hi,hj] with [hq,p,a,b] using
    [subst_pattern,subst_params,subst_field,subst_translate,subst_code,subst_origin]
  exact product_field hq p a b hl hi hj

private theorem apply_filter (e : Γ ⊢[PRAAx] i ≐ j)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) j z ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (filter M) i z ≐ zero) :=
  .impI (a.wk.impE ((congrInst2 (filter M) e (.eqRefl z)).wk.eqSymm.eqTrans .hyp0))

theorem filter_relative (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f))
    (p : Γ ⊢[PRAAx] pattern M d z)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 (filter M) h (params q d f z) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (filter M) (move true q d f g h) (params q d f z) ≐ zero) := by
  refine reflects (translation_embeds false hq hg) (move_lt true hq hg hh) ?_ ?_
  · unfold preserves
    ipra_enter [hi,c] with [hq,hg,p,a] using [subst_total,subst_pattern,subst_params,subst_args]
    exact apply_filter (permutation_at false _ _ _ _ _) (filter_mul hq hg hi p a c)
  · have u := (permutation_at (Γ := Γ) false q d f g (move true q d f g h)).eqTrans
      (undo_move true hq hg hh)
    exact apply_filter u b

theorem filter_inverse (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (p : Γ ⊢[PRAAx] pattern M d z)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (filter M) (move true q d f g zero) (params q d f z) ≐ zero) :=
  filter_relative (h := zero) hq hg (total_pos d f hq) p a (filter_zero M d f z hq)

#print axioms filter_mul
#print axioms filter_relative
#print axioms filter_inverse

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed
