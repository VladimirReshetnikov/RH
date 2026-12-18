import IPRADerivations.Analysis.Polynomials.Products.RationalIdentityLookup
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-! # Reindexing a rectangular table before a lookup

A second dictionary can permute repeated entries or reduce addresses
modulo the dictionary size without changing the resulting table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAddressMap

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianRationalFiberVandermonde (subst_table)
open RationalTableExt (sameCells sameList table_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W B T : PTm n}

def fixesLookup (W B : PTm n) :=
  Fm.all (get (Syn.shift W) (get (Syn.shift B) (var 0)) ≐ get (Syn.shift W) (var 0))

ipra_subst fixesLookup [Syn.subst_shift,Syn.shift_subst]

theorem identity_fixes (size : Γ ⊢[PRAAx] fstT W ≐ T) :
    Γ ⊢[PRAAx] fixesLookup W (redirect (pairT T zero) (identity (succ T))) := by
  unfold fixesLookup
  ipra_enter [] with [size] using [subst_get,subst_redirect,
    LeanProofs.IPRA.Foundations.RuntimePermutationWords.subst_identity]
  ipra_scope j sh Δ shifting [W,T]
  have read := get_pair (Γ := Δ) T' (identity (succ T')) j
  have h := read.eqTrans (identity_lookup _ _ (div_mod_at (.eqRefl _)).andE₂)
  have e := get_periodic (Γ := Δ) W' j
  ipra_rw [size] at e using [subst_get]
  unfold redirect
  ipra_rw [fst_pair T' zero] using [subst_get]
  exact (get_congr W' h).eqTrans e.eqSymm

theorem matrix_after (U h k : PTm n) (ok : Γ ⊢[PRAAx] fixesLookup W B) :
    Γ ⊢[PRAAx] matrix W (matrix B U h k) h k ≐ matrix W U h k := by
  apply table_ext
  unfold sameCells sameList
  ipra_enter [hi,hj] with [ok] using [subst_matrix,subst_fixesLookup,subst_table,subst_entry]
  ipra_scope [i,j] sh Δ shifting [W,B,U,h,k]
  have read := matrix_at B' U' h' k' i j hi hj
  refine (matrix_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matrix_at _ _ _ _ _ _ hi hj).eqSymm)
  refine (get_congr W' read).eqTrans ?_
  ipra_specialize ok at (GaussianPolynomialDeterminantTerms.cell U' i j) as e using [fixesLookup]
  exact e

#print axioms identity_fixes
#print axioms matrix_after

end LeanProofs.IPRA.Analysis.RationalAddressMap
