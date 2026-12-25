import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Taking both coordinate rows from the same sample program

The free inputs of the program are the basis index, the place
and a common parameter. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell table subst_table)
open RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i : PTm n}

private def sampleBody (Z : PTm 3) : PTm 3 :=
  inst3 Z (var 1) (fstT (var 2)) (sndT (var 2))

def realSamples (Z : PTm 3) (d j x : PTm n) :=
  table (fstT (sampleBody Z)) one d (pairT j x)

def imagSamples (Z : PTm 3) (d j x : PTm n) :=
  table (sndT (sampleBody Z)) one d (pairT j x)

ipra_subst realSamples [subst_table,subst_pairT]
ipra_subst imagSamples [subst_table,subst_pairT]

theorem realSamples_at (Z : PTm 3) (j x : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] cell (realSamples Z d j x) zero i ≐ fstT (inst3 Z i j x) := by
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  ipra_table h hi [sampleBody,subst_inst3,subst_fstT,subst_sndT]

theorem imagSamples_at (Z : PTm 3) (j x : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] cell (imagSamples Z d j x) zero i ≐ sndT (inst3 Z i j x) := by
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  ipra_table h hi [sampleBody,subst_inst3,subst_fstT,subst_sndT]

theorem samples_at (Z : PTm 3) (j x : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] atPoint (realSamples Z d j x) (imagSamples Z d j x) i (inst3 Z i j x) :=
  .andI (rationalEq_of_eq (realSamples_at Z j x hi)) (rationalEq_of_eq (imagSamples_at Z j x hi))

#print axioms realSamples_at
#print axioms imagSamples_at
#print axioms samples_at

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
