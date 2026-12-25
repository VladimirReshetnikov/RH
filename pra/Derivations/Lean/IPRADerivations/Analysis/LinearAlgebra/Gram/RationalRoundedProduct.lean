import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOuterPerturbation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalLinearity

/-! # Multiplication errors for rounded complex samples

Rounding affects both the functional applied to a product and the
product of the two evaluations. The former uses a bound on the
multiplication table and the latter uses two outer product bounds. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open RationalBlockTriangular (matAdd)
open RationalDeterminantFamily (boundedEntries)
open RationalEmbeddedLength (entries entries_congr entries_mono entries_add entries_sub
  entries_scale_nat)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d D X Y U V Q A H c : PTm n}

def productCost (d D A H c : PTm n) :=
  H + d*(c*D) + (outerCost A c + outerCost A c)

def realResidual (E d Q U V : PTm n) :=
  matSub (scaleMat (natCode Q) (form E d U) d d)
    (matSub (outer U U d) (outer V V d) d d) d d

def imagResidual (E d Q U V : PTm n) :=
  matSub (scaleMat (natCode Q) (form E d V) d d)
    (matAdd (outer U V d) (outer V U d) d d) d d

theorem real_rounded (hq : Γ ⊢[PRAAx] le one Q) (table : Γ ⊢[PRAAx] boundedEntries E d d D)
    (x : Γ ⊢[PRAAx] entries X one d A) (y : Γ ⊢[PRAAx] entries Y one d A)
    (u : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) X one d) U one d) one d c)
    (v : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) Y one d) V one d) one d c)
    (err : Γ ⊢[PRAAx] entries (scaleMat (natCode Q) (realError E d X Y) d d) d d H) :
    Γ ⊢[PRAAx] entries (realResidual E d Q U V) d d (Q*productCost d D A H c) := by
  have l := entries_sub (entries_scale_nat Q err) (scaled_form_bound Q table u)
  have r := entries_sub (outer_error hq x x u u) (outer_error hq y y v v)
  refine entries_mono (entries_congr ?_ (entries_add l r)) ?_
  · unfold realResidual realError outer
    ipra_mat_expr [form_sub_scale E d X U (natCode Q)]
  · refine le_congr (.eqRefl _) ?_ (le_refl _)
    unfold productCost
    ipra_ring

theorem imag_rounded (hq : Γ ⊢[PRAAx] le one Q) (table : Γ ⊢[PRAAx] boundedEntries E d d D)
    (x : Γ ⊢[PRAAx] entries X one d A) (y : Γ ⊢[PRAAx] entries Y one d A)
    (u : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) X one d) U one d) one d c)
    (v : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) Y one d) V one d) one d c)
    (err : Γ ⊢[PRAAx] entries (scaleMat (natCode Q) (imagError E d X Y) d d) d d H) :
    Γ ⊢[PRAAx] entries (imagResidual E d Q U V) d d (Q*productCost d D A H c) := by
  have l := entries_sub (entries_scale_nat Q err) (scaled_form_bound Q table v)
  have r := entries_add (outer_error hq x y u v) (outer_error hq y x v u)
  refine entries_mono (entries_congr ?_ (entries_add l r)) ?_
  · unfold imagResidual imagError outer
    ipra_mat_expr [form_sub_scale E d Y V (natCode Q)]
  · refine le_congr (.eqRefl _) ?_ (le_refl _)
    unfold productCost
    ipra_ring

#print axioms real_rounded
#print axioms imag_rounded

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
