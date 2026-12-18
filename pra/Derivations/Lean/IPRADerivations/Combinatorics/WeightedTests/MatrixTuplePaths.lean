import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePaths
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFixed

/-! # Masks with transitive free positions

For a locked entry (i,j), every two-step path from i to j must
meet a locked entry. Then each contribution to the matrix product
equals the contribution from multiplying identity matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {M : PTm 3} {q d f z g h i t j l : PTm n}

def barrier (M : PTm 3) (d z i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    (inst3 M (Syn.shift i) (var 0) (Syn.shift z) ≐ one) ⋎
    (inst3 M (var 0) (Syn.shift j) (Syn.shift z) ≐ one))

def pattern (M : PTm 3) (d z : PTm n) :=
  Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift d)) ⟶
    lt (var 0) (Syn.shift (Syn.shift d)) ⟶
      (inst3 M (var 1) (var 0) (Syn.shift (Syn.shift z)) ≐ zero) ⋎
      ((inst3 M (var 1) (var 0) (Syn.shift (Syn.shift z)) ≐ one) ⋏
        barrier M (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift z)) (var 1) (var 0))))

ipra_subst barrier [Syn.subst_shift,Syn.shift_subst,subst_inst3]
ipra_subst pattern [Syn.subst_shift,Syn.shift_subst,subst_inst3,subst_barrier]

theorem barrier_at (b : Γ ⊢[PRAAx] barrier M d z i j) (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] (inst3 M i t z ≐ one) ⋎ (inst3 M t j z ≐ one) := by
  ipra_elim b at t with [ht] using [barrier,subst_inst3]

theorem pattern_at (p : Γ ⊢[PRAAx] pattern M d z)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] (inst3 M i j z ≐ zero) ⋎ ((inst3 M i j z ≐ one) ⋏ barrier M d z i j) := by
  ipra_elims p at [i,j] with [hi,hj] using [pattern,subst_inst3,subst_barrier]

theorem fixed_entry (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (e : Γ ⊢[PRAAx] inst3 M i j z ≐ one) :
    Γ ⊢[PRAAx] matrixEntry q d (get q d (code q d f g) l) i j ≐
      matrixEntry q d (identity q d) i j := by
  have b := fixed_at a hl hi hj
  unfold field at b
  ipra_rw [e,one_mul,one_mul,origin_get _ hq hl] at b using [subst_digit]
  exact b

private theorem fixed_term (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 (filter M) h (params q d f z) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (ht : Γ ⊢[PRAAx] lt t d) (e : Γ ⊢[PRAAx] inst3 M i j z ≐ one)
    (p : Γ ⊢[PRAAx] barrier M d z i j) :
    Γ ⊢[PRAAx] matrixEntry q d (get q d (code q d f g) l) i t *
      matrixEntry q d (get q d (code q d f h) l) t j ≐
      matrixEntry q d (identity q d) i t * matrixEntry q d (identity q d) t j := by
  ipra_cases (barrier_at p ht) as [left,right] with [hq,a,b,hl,hi,hj,ht,e]
  · have u := fixed_entry hq a hl hi ht left
    ipra_cases (eq_or_ne i t) as [eq,ne] with [hq,b,hl,hi,hj,ht,e,u]
    · refine congrMul u (fixed_entry hq b hl ht hj ?_)
      ipra_rw [← eq,e] using [subst_inst3]
    · ipra_rw [u,entry_identity hq hi ht,eqb_of_ne ne,zero_mul,zero_mul]
  · have v := fixed_entry hq b hl ht hj right
    ipra_cases (eq_or_ne t j) as [eq,ne] with [hq,a,hl,hi,hj,ht,e,v]
    · refine congrMul (fixed_entry hq a hl hi ht ?_) v
      ipra_rw [eq,e] using [subst_inst3]
    · ipra_rw [v,entry_identity hq ht hj,eqb_of_ne ne,mul_zero,mul_zero]

theorem product_fixed (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] neg (inst2 (filter M) g (params q d f z) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 (filter M) h (params q d f z) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (e : Γ ⊢[PRAAx] inst3 M i j z ≐ one) (p : Γ ⊢[PRAAx] barrier M d z i j) :
    Γ ⊢[PRAAx] matrixEntry q d (mul q d (get q d (code q d f g) l)
      (get q d (code q d f h) l)) i j ≐ matrixEntry q d (identity q d) i j := by
  refine (mul_of_terms (c := identity q d) (e := identity q d) hq hi hj ?_).eqTrans ?_
  · unfold sameTerms
    ipra_enter [ht] with [hq,a,b,hl,hi,hj,e,p] using
      [subst_barrier,subst_params,subst_matrixEntry,subst_identity,subst_get,subst_code,subst_inst3]
    exact fixed_term hq a b hl hi hj ht e p
  · ipra_rw [identity_mul hq (identity_lt _ hq)] using [subst_matrixEntry]

#print axioms fixed_entry
#print axioms product_fixed

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed
