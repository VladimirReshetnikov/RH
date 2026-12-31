import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelColumn
import IPRADerivations.Foundations.BoundedDigitPacking
import IPRADerivations.Foundations.PowerTactics

/-! # Packing a regular matrix at a finite level

One column per block column suffices. Each column contributes u*h
residues modulo K, so at most K^(h*(u*v)) words are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalLevelFamily

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedDigitPacking
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (F : PTm 2) (u v h K x j : PTm n) :=
  residue (colProgram F) (u*h) K (colArgs u v h x j)

ipra_subst entry [subst_residue,subst_colArgs]

def args (u v h K x : PTm n) := pairT u (pairT v (pairT h (pairT K x)))

ipra_subst args [subst_pairT]

def digits (F : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1)))
    (entry F (var 1) (var 2) (var 3) (var 4) (var 5) (var 0) : PTm 6)

theorem digit_at (F : PTm 2) (u v h K x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (digits F) j (args u v h K x) ≐ entry F u v h K x j := by
  refine (subst_pairVector_eq (k := 4) (entry F (var 1) (var 2) (var 3) (var 4) (var 5) (var 0))
    j ![u,v,h,K,x]).eqTrans ?_
  rw [subst_entry]
  exact .eqRefl _

def word (F : PTm 2) (u v h K x : PTm n) :=
  FiniteSetExponential.code (digits F) v (pw K (u*h)) (args u v h K x)

ipra_subst word [FiniteSetExponential.code,subst_ap2,pw,subst_args]

theorem word_bound (F : PTm 2) (u v h K x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (word F u v h K x) (pw K (h*(u*v))) := by
  have b := FiniteSetExponential.code_lt (digits F) (Common.pos_of_one_le (pw_one_le hk (u*h)))
    v (args u v h K x)
  exact lt_congr (.eqRefl _) (by ipra_pow_eq) b

theorem digits_small (F : PTm 2) (u v h K x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] smallDigits (digits F) v (pw K (u*h)) (args u v h K x) := by
  unfold smallDigits
  ipra_enter [_hj] with [hk] using [subst_inst2,subst_args,pw]
  ipra_scope j _ _ shifting [u,v,h,K,x]
  exact lt_congr (digit_at F u' v' h' K' x' j).eqSymm (.eqRefl _)
    (residue_bound _ _ _ _ hk)

variable {F : PTm 2} {E a u v h K x y j : PTm n}

theorem digits_iff (hk : Γ ⊢[PRAAx] le one K) (hh : Γ ⊢[PRAAx] le one h)
    (l : Γ ⊢[PRAAx] regular F E a u v h K x) (r : Γ ⊢[PRAAx] regular F E a u v h K y)
    (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] Fm.iff (inst2 (digits F) j (args u v h K x) ≐ inst2 (digits F) j (args u v h K y))
      (congruent (colProgram F) (u*h) one K (colArgs u v h x j) (colArgs u v h y j)) := by
  ipra_rw [digit_at F u v h K x j,digit_at F u v h K y j] using [subst_inst2,subst_args]
  exact residue_iff _ _ _ _ _ hk (integral_col hh l hj) (integral_col hh r hj)

theorem word_iff (hk : Γ ⊢[PRAAx] le one K) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (l : Γ ⊢[PRAAx] regular F E a u v h K x) (r : Γ ⊢[PRAAx] regular F E a u v h K y) :
    Γ ⊢[PRAAx] Fm.iff (word F u v h K x ≐ word F u v h K y)
      (congruent F (u*h) (v*h) K x y) := by
  refine (BoundedDigitPacking.code_iff (digits F) v _ _ _ (pw_one_le hk (u*h))
    (digits_small F u v h K x hk) (digits_small F u v h K y hk)).iffTrans (.iffI ?_ ?_)
  · ipra_enter [e] with [basis,hh,unit,l,r,hk]
    apply congruent_of_columns basis hh unit l r
    unfold sameColumns
    ipra_enter [hj] with [e,hk,hh,l,r] using [subst_equalDigits,subst_args,subst_regular,
      subst_congruent,subst_colArgs]
    exact (digits_iff hk hh l r hj).iffMp (equal_digits_at e hj)
  unfold equalDigits
  ipra_enter [e,hj] with [hk,hh,l,r] using [subst_congruent,subst_regular,subst_inst2,subst_args]
  exact (digits_iff hk hh l r hj).iffMpr (congruent_col hh e hj)

#print axioms digit_at
#print axioms word_bound
#print axioms digits_small
#print axioms digits_iff
#print axioms word_iff

end LeanProofs.IPRA.Analysis.RationalLevelFamily
