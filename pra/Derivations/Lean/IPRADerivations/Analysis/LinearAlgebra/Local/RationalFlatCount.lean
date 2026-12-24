import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowSearch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatRows

/-! # Count the occupied class and word pairs

The rectangular box uses the same packed parameters as the graded one.
Its rank splits into one block of words for each class address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatProgram : PTm 2 :=
  PackedRows.program (n := 5) (flatBit (var 1) (var 2) (var 3) (var 4) (var 5) (var 0))

def flatTotal (E e d D v : PTm n) :=
  rank flatProgram (classLimit d D * wordLimit e d D v) (rowParams E e d D v)

ipra_subst flatTotal [rank,subst_ap2,subst_classLimit,subst_wordLimit,subst_rowParams]

theorem flatProgram_at (E e d D v z : PTm n) :
    Γ ⊢[PRAAx] inst2 flatProgram z (rowParams E e d D v) ≐ flatBit E e d D v z := by
  have h := PackedRows.program_at (Γ := Γ) (n := 5)
    (flatBit (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)) z ![E,e,d,D,v]
  rw [subst_flatBit] at h
  exact h

theorem flat_kept (E e d D v z : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 flatProgram z (rowParams E e d D v) ≐ zero))
      (flatBit E e d D v z ≐ one) := by
  ipra_rw [flatProgram_at]
  exact .iffI (.impI (FiniteGluing.one_of_ne (flatBit_cases _ _ _ _ _ _) Prf.hyp0))
    (.impI (.impI (BoundedReflection.one_ne_zero _ (Prf.hyp0.wk.eqSymm.eqTrans Prf.hyp0))))

#print axioms subst_flatTotal
#print axioms flatProgram_at
#print axioms flat_kept

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
