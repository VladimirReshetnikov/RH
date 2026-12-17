import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagFieldCharacter

/-! # Test all adjacent positions in two field-linear column lists -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat subst_isRatField subst_isBlockAlgMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B u s j h : PTm n}

def fieldProbes (A B u s h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    fieldProbe (Syn.shift A) (Syn.shift B) (Syn.shift u) (var 0) (Syn.shift h))

theorem comparison_of_probe (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h B)
    (pos : Γ ⊢[PRAAx] lt j s)
    (ok : Γ ⊢[PRAAx] fieldProbe A B u j h) :
    Γ ⊢[PRAAx] agreement A B (u*h) (zero+j*h) h := by
  have bound : Γ ⊢[PRAAx] lt (j+one) (s+one) := by ipra_le! with [pos]
  ipra_rw [zero_add (j*h)] using [subst_agreement]
  exact agreement_of_field_probe field ha hb bound ok

theorem comparisons_of_probes (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h B)
    (rows : Γ ⊢[PRAAx] fieldProbes A B u s h) :
    Γ ⊢[PRAAx] comparisons A B (u*h) zero h s := by
  have tests := rows.allOpen
  unfold comparisons
  ipra_enter [pos] with [field,ha,hb] using [subst_agreement,subst_isRatField,subst_isBlockAlgMat]
  exact comparison_of_probe field ha hb pos (tests.wk.impE pos)

#print axioms comparison_of_probe
#print axioms comparisons_of_probes

end LeanProofs.IPRA.Analysis.RationalTailSystem
