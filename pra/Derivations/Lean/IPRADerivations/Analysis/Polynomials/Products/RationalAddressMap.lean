import IPRADerivations.Analysis.Polynomials.Products.RationalAddressRanges

/-! # Changing a coefficient dictionary on a rectangular table

A pair of the last valid index and a sequence gives a total lookup
by reduction modulo its positive size. A dictionary preserving the
address range acts on each table in a stack without changing the
bound on its entries. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalAddressMap

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalAddressScale (address address_indices inRange inRange_at)
open RationalMatrixAlgebra (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W L j k : PTm n}

def get (W i : PTm n) := entry (sndT W) (rem i (succ (fstT W)))

def redirect (W D : PTm n) := pairT (fstT W) D

def matrixBody : PTm 3 :=
  get (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def matrix (W U h k : PTm n) := table matrixBody h k (pairT W U)

ipra_subst get
ipra_subst redirect
ipra_subst matrix [subst_table]

theorem get_congr (W : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] get W i ≐ get W j := by
  ipra_rw [h] using [subst_get]

theorem get_pair (k D j : PTm n) :
    Γ ⊢[PRAAx] get (pairT k D) j ≐ entry D (rem j (succ k)) := by
  unfold get
  ipra_rw [fst_pair k D,snd_pair k D]

theorem read_dictionary (D : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ (fstT W))) :
    Γ ⊢[PRAAx] get (redirect W D) j ≐ entry D j :=
  (get_pair _ _ _).eqTrans (entry_congr (.eqRefl _) (Division.div_mod_of_lt (.eqRefl _) hj).andE₂)

theorem get_periodic (W j : PTm n) :
    Γ ⊢[PRAAx] get W j ≐ get W (rem j (succ (fstT W))) :=
  entry_congr (.eqRefl _) (Division.rem_idempotent (x := j) (.eqRefl _)).eqSymm

theorem redirect_periodic (W D j : PTm n) :
    Γ ⊢[PRAAx] get (redirect W D) j ≐ get (redirect W D) (rem j (succ (fstT W))) := by
  have h := get_periodic (Γ := Γ) (redirect W D) j
  unfold redirect at h
  ipra_rw [fst_pair (fstT W) D] at h using [subst_get]
  exact h

theorem matrix_at (W U h k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrix W U h k) i j ≐ get W (cell U i j) := by
  refine (table_lookup matrixBody h k (pairT W U) i j hi hj).eqTrans ?_
  ipra_eval [matrixBody]

def preservesRange (L B : PTm n) :=
  Fm.all (lt (var 0) (length (Syn.shift L)) ⟶ lt (get (Syn.shift B) (var 0)) (length (Syn.shift L)))

ipra_subst preservesRange [Syn.subst_shift,Syn.shift_subst,subst_length,subst_get]

theorem preserve_at {B j : PTm n} (ok : Γ ⊢[PRAAx] preservesRange L B)
    (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] lt (get B j) (length L) := by
  ipra_elim ok at j with [hj] using [preservesRange,subst_length,subst_get]

theorem mapped_in_range {f : PTm 2} {B y y' d h u : PTm n}
    (ok : Γ ⊢[PRAAx] preservesRange L B) (old : Γ ⊢[PRAAx] inRange f L y d h k)
    (hu : Γ ⊢[PRAAx] lt u (d*h*k))
    (eq : let t := quo (quo u k) h
      Γ ⊢[PRAAx] inst2 f t y' ≐ matrix B (inst2 f t y) h k) :
    Γ ⊢[PRAAx] lt (address f y' h k u) (length L) := by
  have a := (address_indices hu).andE₂
  have e := (cell_congr eq (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ a.andE₁ a.andE₂)
  exact lt_congr e.eqSymm (.eqRefl _) (preserve_at ok (inRange_at old hu))

#print axioms read_dictionary
#print axioms matrix_at
#print axioms mapped_in_range

end LeanProofs.IPRA.Analysis.RationalAddressMap
