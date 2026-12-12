import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMinors

/-! To price the inverse of D, find an integral first column y with
D y = c e₀ in the power basis. Multiplication by the computed inverse
recovers precisely its scaled coefficients, in reverse basis order.
No other columns of the solution need be supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open RationalGaussianEmbedding (embed embed_multiply embed_canonical scalarOne embed_one subst_embed)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedColumn (first at_first restrict subst_first)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same lift mul assoc trans symm compose refl subst_lift subst_mul)
open TerminalInverseCheck (witness)
open TerminalInverseColumn (regular)
open TerminalLocalCoefficient (integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralFirst (p Y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p) (cell (Syn.shift Y) (var 0) zero))

ipra_subst integralFirst [subst_integral,Syn.subst_shift,Syn.shift_subst]

def onUnit (p A Y m c : PTm n) :=
  first (diagonal (embed c) m m) (mul A (lift Y m) m) m ⋏ integralFirst p Y m

ipra_subst onUnit [subst_diagonal,subst_first,subst_mul,subst_lift,subst_embed,subst_integralFirst]

theorem recover_column (p A U Y m c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (undo : Γ ⊢[PRAAx] same (mul U A m) (lift (unit m) m) m)
    (h : Γ ⊢[PRAAx] onUnit p A Y m c) :
    Γ ⊢[PRAAx] first (mul U (diagonal (embed c) m m) m) (lift Y m) m := by
  have a := TerminalIndexedColumn.compose U h.andE₁
  have b := symm (assoc (Γ := Γ) U A (lift Y m) m)
  have d := compose undo (refl (lift Y m) m)
  have e := (TerminalLatticeMap.identity p Y m hp).andE₂
  have g := trans e (TerminalLatticeNeutral.right Y m)
  have k := TerminalIndexedMatrix.trans d g
  exact TerminalIndexedColumn.join (TerminalIndexedColumn.join a (restrict b)) (restrict k)

private theorem weighted_of_image (p c x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] integral p y)
    (e : Γ ⊢[PRAAx] embed (multiply c x) ≐ embed y) :
    Γ ⊢[PRAAx] TerminalWeightedLocal.weighted p c x := by
  have t : Γ ⊢[PRAAx] embed (multiply y scalarOne) ≐ embed y :=
    (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) embed_one).eqTrans
      (qmul_one_right _ (embed_canonical _)))
  have eq := canonical_equal_of_embedding _ _ (multiply_guard _ _) (multiply_guard _ _)
    (e.eqTrans t.eqSymm)
  exact TerminalLocalCoefficient.transfer _ eq (integral_multiply _ _ _ hp hy (integer _ _ hp))

theorem column_digits (p F D Y m c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (rk : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m)
    (h : Γ ⊢[PRAAx] onUnit p (action F D m) Y m c) :
    Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p c (witness F D m) m := by
  let W := witness F D m
  have cancel := trans (commute F W D m) (inverse_action F D m hm len hf hd rk)
  have a := recover_column p _ (action F W m) Y m c hp cancel h
  have int := h.andE₂
  change Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p c W m
  unfold TerminalWeightedCompanion.rows
  ipra_enter [hi] with [a,int,hp] using [subst_mul,subst_action,subst_first,subst_lift,
    subst_diagonal,subst_embed,subst_integralFirst,Fermat.subst_prime]
  ipra_scope i sh Δ shifting [F,W,Y,m,c]
  have j := slot_range m' i hi
  have t := (embed_multiply c' (cell W' i zero) (Γ := Δ)).eqTrans
    (qmul_congr (.eqRefl _) (TerminalIndexedReadback.first_cell F' W' m' i hi).eqSymm)
  have lower := le_trans (Common.one_le_succ _) hi
  have u := (TerminalIndexedScale.right (action F' W' m') (embed c') m' _ zero j lower).eqSymm
  have v := (at_first a j).eqTrans (matrix_lookup Y' m' m' _ zero j lower)
  ipra_specialize int at (slot m' i) as y with [j] using [integralFirst,subst_integral]
  exact weighted_of_image _ _ _ _ hp y (t.eqTrans (u.eqTrans v))

#print axioms recover_column
#print axioms column_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
