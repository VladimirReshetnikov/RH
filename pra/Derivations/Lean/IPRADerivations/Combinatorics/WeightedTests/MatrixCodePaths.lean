import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeInverse
import IPRADerivations.Foundations.BlockDigit

/-! # Matrix entries as sums over intermediate indices

The entry at (i,j) is digit d*i+j in the square code. To compare
two products at (i,j), it suffices to compare their contributions
through each intermediate index t. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_block power_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d a b c e i t j : PTm n}

def matrixEntry (q d a i j : PTm n) := digit q a (d*i+j)

ipra_subst matrixEntry [subst_digit]

theorem entry_basis (a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (act q d a (pw q j)) i ≐ matrixEntry q d a i j :=
  (entry a hq hi hj).eqTrans (digit_block _ _ (le_trans Common.one_le_two hq) hj)

theorem entry_identity (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matrixEntry q d (identity q d) i j ≐ eqb i j := by
  refine (entry_basis _ hq hi hj).eqSymm.eqTrans ?_
  ipra_rw [identity_act hq (basis_lt hq hj),power_digit _ _ _ hq] using [subst_digit]

theorem entry_mul (a b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matrixEntry q d (mul q d a b) i j ≐
      rem (dot q d (digit (pw q d) a i) (act q d b (pw q j))) q := by
  have pos := le_trans Common.one_le_two hq
  refine (entry_basis _ hq hi hj).eqSymm.eqTrans ?_
  ipra_rw [mul_act _ _ _ _ pos] using [subst_digit]
  exact act_at _ _ pos hi

def sameTerms (q d a b c e i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    matrixEntry (Syn.shift q) (Syn.shift d) (Syn.shift a) (Syn.shift i) (var 0) *
    matrixEntry (Syn.shift q) (Syn.shift d) (Syn.shift b) (var 0) (Syn.shift j) ≐
    matrixEntry (Syn.shift q) (Syn.shift d) (Syn.shift c) (Syn.shift i) (var 0) *
    matrixEntry (Syn.shift q) (Syn.shift d) (Syn.shift e) (var 0) (Syn.shift j))

ipra_subst sameTerms [Syn.subst_shift,Syn.shift_subst,subst_matrixEntry]

private theorem terms_at (h : Γ ⊢[PRAAx] sameTerms q d a b c e i j)
    (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] matrixEntry q d a i t * matrixEntry q d b t j ≐
      matrixEntry q d c i t * matrixEntry q d e t j := by
  ipra_elim h at t with [ht] using [sameTerms,subst_matrixEntry]

theorem mul_of_terms (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] sameTerms q d a b c e i j) :
    Γ ⊢[PRAAx] matrixEntry q d (mul q d a b) i j ≐ matrixEntry q d (mul q d c e) i j := by
  refine (entry_mul _ _ hq hi hj).eqTrans (Prf.eqTrans ?_ (entry_mul _ _ hq hi hj).eqSymm)
  refine congrAp2 remF ?_ (.eqRefl _)
  unfold dot
  apply sum_congr_bounded
  ipra_enter [ht] with [hq,hj,h] using [subst_digit,subst_act,subst_sameTerms,pw]
  have term (u v : PTm (n+1)) := congrMul (digit_block u (Syn.shift i)
    (le_trans Common.one_le_two hq) ht) (entry_basis v hq ht hj)
  exact (product_at _ _ _ _).eqTrans ((term _ _).eqTrans
    ((terms_at h ht).eqTrans ((term _ _).eqSymm.eqTrans (product_at _ _ _ _).eqSymm)))

#print axioms entry_identity
#print axioms mul_of_terms

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
