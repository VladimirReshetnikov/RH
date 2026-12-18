import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramAuxiliaryMaximum
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoverUnits
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm

/-! # Auxiliary columns supported at a single coordinate

With unit row weights each coordinate column contributes exactly one.
The positive cover of the maximum is one over one even when there are
no auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RowGramAuxiliaryMaximum

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (norm_one)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_one_left multiply_zero_right)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalIntervalMaximum (empty)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalPositiveCover (top bottom subst_top subst_bottom cover_one cover_zero)
open RationalSumSingle (supportedAt sum_value)
open TerminalRowGramDiagonal (normBody diagonalValue norm_body_at)
open private squared_norm_zero from
  IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm

variable {n : ℕ} {Γ : List (Fm PTm n)} {A b j k N r : PTm n}

def coordinate (A b j k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    cell (Syn.shift A) (var 0) (Syn.shift j) ≐ delta (var 0) (Syn.shift k))

ipra_subst coordinate [Syn.subst_shift,Syn.shift_subst]

theorem coordinate_value (x : PTm n) (hk : Γ ⊢[PRAAx] lt k b)
    (h : Γ ⊢[PRAAx] coordinate A b j k) :
    Γ ⊢[PRAAx] diagonalValue one A b x j ≐ scalarOne := by
  let y := pairT A (pairT x (pairT j j))
  have wf := normalize_well_formed (Γ := Γ) (ZT.ofNat one) one (le_refl one)
  refine sum_value (normBody one) b k y scalarOne hk ?_ ?_ wf
  · unfold supportedAt
    ipra_enter [hi,ne] with [h] using [y,subst_coordinate,RationalGaussianEmbedding.subst_scalarZero]
    ipra_specialize h at (var 0) as e with [hi] using [coordinate]
    exact (norm_body_at one _ _ _ _).eqTrans ((multiply_congr (.eqRefl _)
      ((qnormSq_congr (e.eqTrans (delta_unequal _ _ ne))).eqTrans squared_norm_zero)).eqTrans
        (multiply_zero_right _))
  · ipra_specialize h at k as e with [hk] using [coordinate]
    have a : Γ ⊢[PRAAx] inst2 one k x ≐ one := by ipra_eval
    exact (norm_body_at one _ _ _ _).eqTrans ((multiply_congr (GaussianRationalSyntheticBounds.natCode_congr a)
      ((qnormSq_congr (e.eqTrans (delta_equal _ _ (.eqRefl _)))).eqTrans norm_one)).eqTrans
        ((multiply_one_left scalarOne).eqTrans (normalize_fixed_point _ wf)))

def unitTail (A b N r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift r) (var 0) ⟶
    diagonalValue one (Syn.shift A) (Syn.shift b) zero (var 0) ≐ scalarOne)

ipra_subst unitTail [Syn.subst_shift,Syn.shift_subst,TerminalRowGramDiagonal.subst_diagonalValue,
  RationalGaussianEmbedding.subst_scalarOne]

theorem maximum_unit (h : Γ ⊢[PRAAx] unitTail A b N r) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] maximum one A b N r zero ≐ scalarOne := by
  have e := maximum_at one A b zero hr
  refine e.andE₂.eqTrans ?_
  ipra_elim h at (RationalIntervalMaximum.point (score one) r N (pairT A (pairT b zero)))
    with [e.andE₁.andE₂,e.andE₁.andE₁] using [unitTail,TerminalRowGramDiagonal.subst_diagonalValue]

theorem unit_parts (h : Γ ⊢[PRAAx] unitTail A b N r) :
    let M := maximum one A b N r zero
    Γ ⊢[PRAAx] top M ≐ one ⋏ bottom M ≐ one := by
  intro M
  ipra_cases lt_or_le r N as [full,none] with [h]
  · have e : _ ⊢[PRAAx] M ≐ scalarOne := maximum_unit h full
    ipra_rw [e] using [subst_top,subst_bottom]
    exact cover_one
  · have e : _ ⊢[PRAAx] M ≐ scalarZero := empty _ _ none
    ipra_rw [e] using [subst_top,subst_bottom]
    exact cover_zero

#print axioms coordinate_value
#print axioms maximum_unit
#print axioms unit_parts

end LeanProofs.IPRA.Analysis.RowGramAuxiliaryMaximum
