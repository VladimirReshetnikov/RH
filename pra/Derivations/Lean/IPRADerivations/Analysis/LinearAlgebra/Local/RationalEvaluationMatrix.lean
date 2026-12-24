import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceRows
import IPRADerivations.Core.BlockSum
import IPRADerivations.Foundations.IntervalBranch

/-! # A matrix of consecutive real and imaginary evaluation rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr sequence sequence_decode)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianPolynomialDeterminantTerms (cell)

private def matrixRow (g : PlaceRows) (q : PTm 1) : PTm 2 :=
  let b := quo (var 0) two
  let w := inst1 q (var 1)
  let i := quo b w
  let j := rem b w
  entry (below (rem (var 0) two) one
    (inst3 g.realPart i j (var 1)) (inst3 g.imagPart i j (var 1))) zero

/-- Copy the raw row codes in lexicographic order of the places. -/
def PlaceRows.matrix (g : PlaceRows) (d q : PTm 1) : PTm 1 :=
  sequence (matrixRow g q) d (var 0)

private theorem matrixRow_at (g : PlaceRows) (q u : PTm 1) :
    let b := quo u two
    inst2 (matrixRow g q) u (var 0) = entry (below (rem u two) one
      (g.real (quo b q) (rem b q)) (g.imag (quo b q) (rem b q))) zero := by
  simp only [inst2,matrixRow,PlaceRows.real,PlaceRows.imag,subst_entry,subst_below,
    quo,rem,subst_ap2,subst_inst1,subst_inst3,InductTactics.subst_one,InductTactics.subst_two,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {Γ : List (Fm PTm 1)} {d n q i j ε : PTm 1}

private theorem matrix_entry (g : PlaceRows) (dim : Γ ⊢[PRAAx] d ≐ two*(n*q))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j q) (hε : Γ ⊢[PRAAx] lt ε two) :
    Γ ⊢[PRAAx] entry (g.matrix d q) ((i*q+j)*two+ε) ≐
      entry (below ε one (g.real i j) (g.imag i j)) zero := by
  have hu := lt_congr (.eqRefl _) ((mul_comm (n*q) two).eqTrans dim.eqSymm)
    (Order.mul_add_lt_mul (Order.mul_add_lt_mul hi hj) hε)
  refine (sequence_decode (matrixRow g q) (x := var 0) hu).eqTrans ?_
  rw [matrixRow_at]
  have outer := BlockSum.qr_block (i := i*q+j) Common.two_pos hε
  have inner := BlockSum.qr_block (i := i) (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)) hj
  have x := (congrAp2 quoF outer.andE₁ (.eqRefl q)).eqTrans inner.andE₁
  have y := (congrAp2 remF outer.andE₁ (.eqRefl q)).eqTrans inner.andE₂
  refine entry_congr ?_ (.eqRefl zero)
  ipra_congr_app below [outer.andE₂,.eqRefl one,congrInst3 g.realPart x y (.eqRefl (var 0)),
    congrInst3 g.imagPart x y (.eqRefl (var 0))] using [subst_below,PlaceRows.real,PlaceRows.imag,quo,rem]

theorem PlaceRows.matrix_real (g : PlaceRows) (k : PTm 1) (dim : Γ ⊢[PRAAx] d ≐ two*(n*q))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (g.matrix d q) ((i*q+j)*two+zero) k ≐ cell (g.real i j) zero k :=
  entry_congr ((matrix_entry g dim hi hj (ε := zero) Common.one_le_two).eqTrans
    (entry_congr (of_lt _ _ (le_refl one)) (.eqRefl zero))) (.eqRefl k)

theorem PlaceRows.matrix_imag (g : PlaceRows) (k : PTm 1) (dim : Γ ⊢[PRAAx] d ≐ two*(n*q))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (g.matrix d q) ((i*q+j)*two+one) k ≐ cell (g.imag i j) zero k :=
  entry_congr ((matrix_entry g dim hi hj (ε := one) (le_refl two)).eqTrans
    (entry_congr (of_le _ _ (le_refl one)) (.eqRefl zero))) (.eqRefl k)

#print axioms matrixRow_at
#print axioms matrix_entry
#print axioms PlaceRows.matrix_real
#print axioms PlaceRows.matrix_imag

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
