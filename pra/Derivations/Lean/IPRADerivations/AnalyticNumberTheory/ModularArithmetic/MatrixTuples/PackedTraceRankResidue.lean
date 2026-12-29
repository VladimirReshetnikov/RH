import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRankSplit

/-! # A trace residue suffices for the rank test

A discrepancy at the working precision cannot hide either the positive
rank or its positive complement. The projector equation still uses
twice that precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (add_congr swap_tail)
open RationalArgmin (rationalEq)
open RationalArithmetic (negative)
open RationalDivision (add_recode_left add_subtract_cancel subtract_self
  rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_add_zero_left
  rationalEq_subtract_congr rationalEq_refl)
open RationalMatrixAlgebra (matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMatrixValuation (modAt small_nat_not_atLeast small_gap_not_atLeast)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_subtract)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m r A : PTm n}

private theorem remove_error (t b : PTm n) :
    Γ ⊢[PRAAx] rationalEq b (RationalDivision.subtract t (RationalDivision.subtract t b)) := by
  let d := RationalDivision.subtract t b
  refine rationalEq_symm (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_add_zero_left b))
  exact ipra_chain [← add_recode_left t (negative d),
    ← add_congr (add_subtract_cancel t b) (.eqRefl (negative d)),
    swap_tail d b (negative d),add_congr (subtract_self d) (.eqRefl b)]

theorem traceSplit_of_rank_residue (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) (hrm : Γ ⊢[PRAAx] lt r m)
    (hs : Γ ⊢[PRAAx] lt m (pw p (a+(a+(a+one)))))
    (sq : Γ ⊢[PRAAx] modAt p (pieceDepth a + pieceDepth a)
      (matMul A A m m m) (scaleMat (natCode (pw p a)) A m m) m m)
    (tr : Γ ⊢[PRAAx] atLeast p (ZT.ofNat (pieceDepth a))
      (RationalDivision.subtract (matTrace A m) (natCode (pw p a*r)))) :
    Γ ⊢[PRAAx] traceSplit p a m A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) a
  have low := Common.one_le_mul _ _ pos hr
  have high := Order.mul_lt_mul_left pos hrm
  have bound : Γ ⊢[PRAAx] lt (pw p a*m) (pw p (pieceDepth a)) :=
    lt_congr (.eqRefl _) (pw_add _ _ _).eqSymm (Order.mul_lt_mul_left pos hs)
  have nz := small_nat_not_atLeast (k := pieceDepth a) hp low (lt_of_le_of_lt (le_of_lt high) bound)
  have gap := small_gap_not_atLeast (k := pieceDepth a) hp high
    (lt_of_le_of_lt (Common.monus_le_self _ _) bound)
  let t := matTrace A m
  let b := natCode (pw p a*r)
  let s := natCode (pw p a*m)
  have e := remove_error (Γ := Γ) t b
  have g := rationalEq_trans (rationalEq_subtract_congr e (rationalEq_refl s))
    (rationalEq_of_eq (swap_tail t (negative (RationalDivision.subtract t b)) (negative s)))
  refine .andI sq (.andI ?_ ?_)
  · ipra_enter [z] with [hp,nz,e,tr]
    exact nz.impE (floor_of_equal _ _ _ _ hp e (atLeast_subtract hp z tr))
  ipra_enter [z] with [hp,gap,g,tr]
  exact gap.impE (floor_of_equal _ _ _ _ hp g (atLeast_subtract hp z tr))

#print axioms traceSplit_of_rank_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
