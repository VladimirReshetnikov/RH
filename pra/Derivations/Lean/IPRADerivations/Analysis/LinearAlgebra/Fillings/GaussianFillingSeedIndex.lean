import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedSupport

/-! # The retained ordinal of the initial filling

A bounded search in the unit column finds the unique occupied row.
The Gram identity guarantees that the search succeeds, including
when there are no active selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_fail all_cases)
open LeanProofs.IPRA.Search (mu)
open GaussianFillingExtension (fits)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_zero_of_terms zeroTerms)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right)
open GaussianScalarColumnSelection (cell_congr)
open SpreadCodedMatrixAlgebra (matId matId_at)
open SpreadOrthogonalProjector (gram adjoint subst_adjoint)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M A D d i : PTm n}

private def zeroEntry : PTm 2 := eqb (cell (var 1) (var 0) zero) qzero

private theorem zero_entry_at (A i : PTm n) :
    inst2 zeroEntry i A = eqb (cell A i zero) qzero := by
  simp only [zeroEntry,inst2,subst_eqb,subst_cell,subst_qzero,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem zero_gram (h : Γ ⊢[PRAAx] allB zeroEntry M A ≐ one) :
    Γ ⊢[PRAAx] cell (gram A M one) zero zero ≐ qzero := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine (right_map_cell (adjoint A M one) A one M one zero zero hz hz).eqTrans
    (sum_zero_of_terms _ _ _ ?_)
  unfold zeroTerms
  ipra_enter [hi] with [h] using [allB,subst_ap2,subst_scalarData,subst_adjoint,subst_qzero]
  have e := all_elim zeroEntry h hi
  rw [zero_entry_at] at e
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) (Common.eq_of_eqb_ne e),
    qmul_zero_right _]

private theorem unit_nonzero (h : Γ ⊢[PRAAx] gram A M one ≐ matId one) :
    Γ ⊢[PRAAx] allB zeroEntry M A ≐ zero := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have e := (cell_congr h (.eqRefl zero) (.eqRefl zero)).eqTrans
    ((matId_at one zero zero hz hz).eqTrans (delta_equal _ _ (.eqRefl _)))
  ipra_cases (all_cases zeroEntry M A) as [off,on] with [e]
  · exact off
  · exact .botE _ (gaussian_one_nonzero.impE (e.eqSymm.eqTrans (zero_gram on)))

def seedIndex (D d : PTm n) := mu zeroEntry (retainedFillingCount D d) (seed D d)

ipra_subst seedIndex [mu,subst_ap2,subst_retainedFillingCount,subst_seed]

theorem seedIndex_spec (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] lt (seedIndex D d) (retainedFillingCount D d) ⋏ initialAt D d (seedIndex D d) := by
  have h := all_fail zeroEntry (unit_nonzero (seed_gram hd fit))
  have e := h.andE₂
  rw [zero_entry_at] at e
  exact .andI h.andE₁ (initialAt_of_seed_ne_zero hd fit h.andE₁ (Common.ne_of_eqb_zero e))

theorem seedIndex_one (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] cell (seed D d) (seedIndex D d) zero ≐ qone := by
  have h := seedIndex_spec hd fit
  exact seed_one hd fit h.andE₁ h.andE₂

theorem seed_zero_of_ne (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (ne : Γ ⊢[PRAAx] neg (i ≐ seedIndex D d)) :
    Γ ⊢[PRAAx] cell (seed D d) i zero ≐ qzero := by
  have h := seedIndex_spec hd fit
  ipra_cases (eq_or_ne (cell (seed D d) i zero) qzero) as [e,nz] with [hd,fit,hi,h,ne]
  · exact e
  · exact .botE _ (ne.impE (initialAt_unique hi h.andE₁ (initialAt_of_seed_ne_zero hd fit hi nz) h.andE₂))

theorem seed_delta (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (seed D d) i zero ≐ delta i (seedIndex D d) := by
  ipra_cases (eq_or_ne i (seedIndex D d)) as [e,ne] with [hd,fit,hi]
  · exact ipra_chain [cell_congr (.eqRefl _) e (.eqRefl _),seedIndex_one hd fit,← delta_equal _ _ e]
  · exact (seed_zero_of_ne hd fit hi ne).eqTrans (delta_unequal _ _ ne).eqSymm

#print axioms subst_seedIndex
#print axioms seedIndex_spec
#print axioms seedIndex_one
#print axioms seed_zero_of_ne
#print axioms seed_delta

end LeanProofs.IPRA.Analysis.GaussianFillingAction
