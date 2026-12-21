import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Tests for reading entries of tables with symbolic dimensions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TableLookupTests

open_ipra
open GaussianRationalFiberVandermonde (table)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j M N : PTm n}

private def body : PTm 3 := (var 0 + fstT (var 2)) * (var 1 + sndT (var 2))

private def products (x y M N : PTm n) := table body M N (pairT x y)

example (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (products x y M N) i j ≐ (i+x)*(j+y) := by
  fail_if_success ipra_table hj hi [body]
  ipra_table hi hj [body]

example (x : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (table (var 0 + var 2) one N x) zero j ≐ zero + x := by
  ipra_table (le_refl one) hj

-- Both arguments of a symbolic program contain projections.
private def nested (f : PTm 2) : PTm 3 :=
  inst2 f (fstT (var 2) + var 0) (sndT (var 2) + var 1)

example (f : PTm 2) (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (table (nested f) M N (pairT x y)) i j ≐ inst2 f (x+i) (y+j) := by
  ipra_table hi hj [nested, subst_inst2]

-- Further arithmetic may be needed after the projections have reduced.
example (f : PTm 2) (x y z : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] inst2 f (x+i) (y+j) ≐ z) :
    Γ ⊢[PRAAx] cell (table (nested f) M N (pairT x y)) i j ≐ z := by
  ipra_table hi hj [nested, subst_inst2]
  exact h

-- A known pair may be supplied in either orientation, with no extra definitions.
example (s a b : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] pairT a b ≐ s) :
    Γ ⊢[PRAAx] cell (table (sndT (var 2)) M N s) i j ≐ b := by
  ipra_table hi hj with [hs]

-- Both the outer ternary program and its binary argument stay symbolic.
private def composed (g : PTm 3) (f : PTm 2) : PTm 3 :=
  inst3 g (inst2 f (var 0) (fstT (var 2))) (var 1) (sndT (var 2))

theorem composed_at (g : PTm 3) (f : PTm 2) (s a b : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hs : Γ ⊢[PRAAx] s ≐ pairT a b) :
    Γ ⊢[PRAAx] cell (table (composed g f) M N s) i j ≐ inst3 g (inst2 f i a) j b := by
  fail_if_success (ipra_table hi hj [composed, subst_inst2, subst_inst3]; done)
  ipra_table hi hj [composed, subst_inst2, subst_inst3] with [hs]

#print axioms composed_at

-- Different generators can encode exactly the same table.
example (x y : PTm n) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] table (fstT (var 2)) M N (pairT x y) ≐ table (var 2) M N y := by
  ipra_table_ext [hi, hj] with [h] using [GaussianRationalFiberVandermonde.subst_table, subst_pairT]
  refine Prf.eqTrans ?_ (GaussianRationalFiberVandermonde.table_lookup _ _ _ _ _ _ hi hj).eqSymm
  refine (GaussianRationalFiberVandermonde.table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_two]
  exact (fst_pair _ _).eqTrans h

-- The shape and the two constructor witnesses are essential.
example (x : PTm n) (h : Γ ⊢[PRAAx] table (var 2) M N x ≐ table (var 2) N M x) :
    Γ ⊢[PRAAx] table (var 2) M N x ≐ table (var 2) N M x := by
  fail_if_success ipra_table_ext [hi, hj]
  exact h

example (x : PTm n) : Γ ⊢[PRAAx] x ≐ x := by
  fail_if_success ipra_table_ext [hi, hj]
  exact .eqRefl x

-- Even matching lengths and all in-range entries do not determine an
-- arbitrary code. A row may retain a tail beyond its declared length.
open LeanProofs.IPRA.Foundations.Table (scalarShape coordinateTable coordinate_eq_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry drop_zero sequence sequence_decode stack_succ stack_zero)
open LeanProofs.IPRA.Foundations.Table (coordinate_at coordinate_row_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open RationalTableExt (sameCells sameList)

private def box (a t : PTm n) := pairT one (pairT a t)
private def raw (t : PTm n) := box (box zero t) zero

private theorem read_box (a t i : PTm n) : Γ ⊢[PRAAx] entry (box a t) i ≐ a := by
  have h : Γ ⊢[PRAAx] le (length (box a t)) (succ i) :=
    le_congr (fst_pair _ _).eqSymm (.eqRefl _) (Common.one_le_succ _)
  exact (congrFst ((congrAp2 _ h (snd_pair _ _)).eqTrans (drop_zero _))).eqTrans (fst_pair _ _)

private theorem read_raw (t i j : PTm n) : Γ ⊢[PRAAx] cell (raw t) i j ≐ zero :=
  (entry_congr (read_box (box zero t) zero i) (.eqRefl j)).eqTrans (read_box zero t j)

private theorem raw_shape (t : PTm n) : Γ ⊢[PRAAx] scalarShape (raw t) one one := by
  refine .andI (fst_pair _ _) ?_
  ipra_enter [hi] using [raw, box, subst_pairT]
  exact (congrFst (read_box _ _ _)).eqTrans (fst_pair _ _)

private theorem single_code (f : PTm 2) (x a : PTm n)
    (h : Γ ⊢[PRAAx] entry (sequence f one x) zero ≐ a) :
    Γ ⊢[PRAAx] sequence f one x ≐ box a zero := by
  have first := (sequence_decode f (x := x) (show Γ ⊢[PRAAx] lt zero one from le_refl one)).eqSymm.eqTrans h
  exact Common.congrPairT (.eqRefl one)
    ((stack_succ f zero x).eqTrans (Common.congrPairT first (stack_zero f x)))

-- Rebuilding the one-by-one rectangle erases the unused tail for every `t`.
example (t : PTm n) : Γ ⊢[PRAAx] coordinateTable (raw t) one one ≐ raw zero := by
  have row := coordinate_row_at (raw t) one one zero (Γ := Γ) (le_refl one)
  have cell0 := coordinate_at (raw t) one one (i := zero) (j := zero) (Γ := Γ) (le_refl one) (le_refl one)
  refine single_code _ _ _ (row.eqTrans (single_code _ _ _ ?_))
  exact (entry_congr row.eqSymm (.eqRefl _)).eqTrans (cell0.eqTrans (read_raw t _ _))

-- The two codes are 962 and 50 respectively.
example : Γ ⊢[PRAAx] scalarShape (raw one) one one ⋏ scalarShape (raw zero) one one ⋏
    sameCells (raw one) (raw zero) one one ⋏
    coordinateTable (raw one) one one ≐ coordinateTable (raw zero) one one ⋏ neg (raw one ≐ raw zero) := by
  have cells : Γ ⊢[PRAAx] sameCells (raw one) (raw zero) one one := by
    unfold sameCells sameList
    ipra_enter [hi, hj] using [raw, box, subst_pairT]
    exact (read_raw one _ _).eqTrans (read_raw zero _ _).eqSymm
  refine .andI (raw_shape one) (.andI (raw_shape zero)
    (.andI cells (.andI ((coordinate_eq_iff _ _ _ _).iffMpr cells) (.impI ?_))))
  have h : (raw one ≐ raw zero) :: Γ ⊢[PRAAx] raw one ≐ raw zero := .hyp0
  have rows := (pair_components (pair_components h).andE₂).andE₁
  exact succ_ne_zero (pair_components (pair_components rows).andE₂).andE₂

end LeanProofs.IPRA.Analysis.TableLookupTests
