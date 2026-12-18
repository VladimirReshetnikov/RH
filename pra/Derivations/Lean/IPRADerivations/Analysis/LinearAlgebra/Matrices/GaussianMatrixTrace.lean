import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter

/-! # Normalized real traces under realification

Doubling the matrix dimension doubles its real trace. The scaled
identity also applies in dimension zero and uses no division. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl rationalEq_of_eq)
open RationalGaussianProduct (project subst_project)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace constantDiagonal trace_constant)
open RationalRealification (trace_realify)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A s x : PTm n}

def realTrace (A s : PTm n) := matTrace (project A s s) s

ipra_subst realTrace [subst_matTrace,subst_project]

theorem scaled_trace_realified
    (h : Γ ⊢[PRAAx] rationalEq (multiply (natCode s) x) (realTrace A s)) :
    Γ ⊢[PRAAx] multiply (natCode (s*two)) x ≐ matTrace (realified A s s) (s*two) := by
  refine (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans ?_
  exact (multiply_associative _ _ _).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) h).eqTrans (trace_realify _ _ _).eqSymm)

theorem scaled_trace_row {T : PTm 2} {t i : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (multiply (natCode s) x) (realTrace (inst2 T i t) s)) :
    Γ ⊢[PRAAx] multiply (natCode (s*two)) x ≐
      matTrace (inst2 (realifiedRows T) i (pairT s t)) (s*two) := by
  ipra_rw [realifiedRows_at T s t i] using [subst_matTrace]
  exact scaled_trace_realified h

theorem realTrace_of_diagonal {T : PTm 2} {t i : PTm n}
    (h : Γ ⊢[PRAAx] constantDiagonal (inst2 (realRows T) i (pairT s t)) s x) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode s) x) (realTrace (inst2 T i t) s) := by
  apply rationalEq_of_eq
  refine (trace_constant h).eqSymm.eqTrans ?_
  ipra_rw [realRows_at T s t i] using [subst_matTrace]

#print axioms realTrace_of_diagonal
#print axioms scaled_trace_realified
#print axioms scaled_trace_row

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
