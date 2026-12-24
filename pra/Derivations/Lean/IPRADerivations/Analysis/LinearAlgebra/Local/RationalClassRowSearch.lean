import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowFilter
import IPRADerivations.Foundations.PackedRowTerms
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.FiniteGluing

/-! # Counting and selecting rows in the size ordered box

Compile one two-argument program for the acceptance test. Its payload
contains the field, the identity, the two bounds and the cutoff.
Count through t without changing the cutoff used for the grid. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel sel_spec)
open FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v t z r s i k : PTm n}

def rowParams (E e d D v : PTm n) := BoundedSyntax.pack ![E,e,d,D,v]

def rowProgram : PTm 2 :=
  PackedRows.program (n := 5) (rawBit (var 1) (var 2) (var 3) (var 4) (var 5) (var 0))

def rowRank (E e d D v z : PTm n) := rank rowProgram z (rowParams E e d D v)
def rowTotal (E e d D v t : PTm n) := rowRank E e d D v (rawLimit e d D v t)
def rowSelect (E e d D v r : PTm n) := sel rowProgram r (rawLimit e d D v v) (rowParams E e d D v)

ipra_subst rowParams [BoundedSyntax.subst_pack]
ipra_subst rowRank [rank,subst_ap2,subst_rowParams]
ipra_subst rowTotal [subst_rowRank,subst_rawLimit]
ipra_subst rowSelect [subst_sel,subst_rawLimit,subst_rowParams]

theorem rowProgram_at (E e d D v z : PTm n) :
    Γ ⊢[PRAAx] inst2 rowProgram z (rowParams E e d D v) ≐ rawBit E e d D v z := by
  have h := PackedRows.program_at (Γ := Γ) (n := 5)
    (rawBit (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)) z ![E,e,d,D,v]
  rw [subst_rawBit] at h
  exact h

theorem row_kept (E e d D v z : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 rowProgram z (rowParams E e d D v) ≐ zero))
      (rawBit E e d D v z ≐ one) := by
  ipra_rw [rowProgram_at]
  exact .iffI (.impI (FiniteGluing.one_of_ne (rawBit_cases _ _ _ _ _ _) Prf.hyp0))
    (.impI (.impI (BoundedReflection.one_ne_zero _ (Prf.hyp0.wk.eqSymm.eqTrans Prf.hyp0))))

theorem row_select (h : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    let z := rowSelect E e d D v r
    Γ ⊢[PRAAx] lt z (rawLimit e d D v v) ⋏ (rawBit E e d D v z ≐ one) ⋏
      (rowRank E e d D v z ≐ r) := by
  ipra_rcases sel_spec rowProgram h as ⟨hz,kept,eq⟩
  exact ipra_and [hz,(row_kept _ _ _ _ _ _).iffMp kept,eq]

#print axioms subst_rowParams
#print axioms subst_rowRank
#print axioms subst_rowTotal
#print axioms subst_rowSelect
#print axioms rowProgram_at
#print axioms row_kept
#print axioms row_select

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
