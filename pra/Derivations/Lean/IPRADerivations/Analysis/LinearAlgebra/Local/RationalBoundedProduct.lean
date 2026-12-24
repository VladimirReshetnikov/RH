import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStoredIndex

/-! # A bounded operation on indices and residue columns

Given a clean factor t of the norm of β, the short vector provides a
new index s and a companion column. Store the companion modulo s².
This gives a single bounded output for any pair of inputs. The bound
on the box of short vectors is an explicit hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalIntegralBlocks (integerRect integerBasis)
open RationalIntegralRepresentation (norm subst_norm goodClean box)
open RationalShortMultiple (vector coefficient subst_vector subst_coefficient)
open RationalStarAlgebraTraceForm (regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m C t β : PTm n}

def reduced (E m β t : PTm n) := quo (norm E m (vector (regRep E m β) m t)) t

def output (E m C β t : PTm n) :=
  store m C (reduced E m β t) (coefficient (regRep E m β) m t)

def combineAt (E e m C x y : PTm n) :=
  output E m C (combined E e m C x y) (joint E m C x y)

ipra_subst reduced [quo,subst_ap2,subst_norm,subst_vector,subst_regRep]
ipra_subst output [subst_store,subst_reduced,subst_coefficient,subst_regRep]
ipra_subst combineAt [subst_output,subst_combined,subst_joint]

theorem output_spec (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (hm : Γ ⊢[PRAAx] le one m)
    (ib : Γ ⊢[PRAAx] integerRect β m one) (g : Γ ⊢[PRAAx] goodClean E m β t C)
    (cap : Γ ⊢[PRAAx] box E m C (root t m)) :
    let s := reduced E m β t
    let z := output E m C β t
    Γ ⊢[PRAAx] lt z (size m C) ⋏ le one s ⋏ le s C ⋏ accepted E m C z ≐ s := by
  intro s z
  have h := g.andE₁
  have sol := RationalIntegralRepresentation.reduce field base ib hm h.andE₁ h.andE₂.andE₁
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ g.andE₂ cap
  have iy := sol.andE₂.andE₁
  have small := sol.andE₂.andE₂.andE₂.andE₁
  have ok := sol.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact ipra_and [store_lt m (coefficient (regRep E m β) m t) ok.andE₁ small,ok.andE₁,small,
    accept_store base iy hm small ok]

theorem combineAt_spec (x y : PTm n) (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (cap : Γ ⊢[PRAAx] box E m C (root (joint E m C x y) m)) :
    let s := reduced E m (combined E e m C x y) (joint E m C x y)
    let z := combineAt E e m C x y
    Γ ⊢[PRAAx] lt z (size m C) ⋏ le one s ⋏ le s C ⋏ accepted E m C z ≐ s := by
  have g := combine x y field.andE₁.andE₁ base ie hm hC
  exact output_spec field base hm g.andE₁ g.andE₂ cap

#print axioms output_spec
#print axioms combineAt_spec

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
