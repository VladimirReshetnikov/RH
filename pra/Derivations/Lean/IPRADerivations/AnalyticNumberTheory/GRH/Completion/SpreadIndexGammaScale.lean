import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaleProduct
import IPRADerivations.Analysis.Polynomials.Products.RationalAddressPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexNumericRatios

/-! # A single rational multiplier for both auxiliary packets

Compute from the initial coefficient list, before appending the two
ratios and the selected basis. Only the two auxiliary tables of each
packet need to point inside the initial list. For every prime, the
resulting scalar accounts for their costs and both filling costs. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores stores_append stores_self subst_append)
open PhiLower (prime_two)
open Primes (prime)
open RationalAddressScale (content inRange content_nonzero content_bound subst_content subst_inRange)
open RationalArithmetic (multiply subst_multiply)
open RationalMatrixValuation (globalScale subst_globalScale globalScale_nonzero globalScale_lower optimalScale)
open RationalPrimeValuation (value nonzero value_multiply)
open RationalPrimeValuationOrder (product_lower negated_product zle_congr)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

namespace TerminalLatticeSample

variable (L m P c N k G r : PTm n)

def auxiliaryRange :=
  let y := pairT P (pairT r (monus k r))
  let d := c * monus k r
  inRange (auxiliaryMap false) L y d G N ⋏ inRange (auxiliaryMap true) L y d G one

def extraScale (F h : PTm n) :=
  let y := pairT P (pairT r (monus k r))
  let d := c * monus k r
  multiply (globalScale F h N) (multiply (content (auxiliaryMap false) L m y d G N)
    (content (auxiliaryMap true) L m y d G one))

ipra_subst auxiliaryRange [subst_inRange]
ipra_subst extraScale [subst_multiply,subst_globalScale,subst_content]

theorem extra_nonzero (F h : PTm n) :
    Γ ⊢[PRAAx] nonzero (extraScale L m P c N k G r F h) :=
  (value_multiply two _ _ prime_two (globalScale_nonzero _ _ _)
    (value_multiply two _ _ prime_two (content_nonzero _ _ _ _ _ _ _)
      (content_nonzero _ _ _ _ _ _ _)).andE₁).andE₁

theorem extra_lower (F h X : PTm n) {M : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] stores M zero L) (hr : Γ ⊢[PRAAx] auxiliaryRange L P c N k G r) :
    let v := packetScales p M m P c N k G X r
    let b := extraScale L m P c N k G r F h
    Γ ⊢[PRAAx] nonzero b ⋏ zle (v.auxiliary (value p (optimalScale p F h N))) (value p b) := by
  intro v b
  refine product_lower hp (globalScale_lower F h N hp) (product_lower hp
    (.andI (content_nonzero _ _ _ _ _ _ _) ?_) (.andI (content_nonzero _ _ _ _ _ _ _)
      (content_bound m hp hs hr.andE₂)))
  refine zle_congr (ZT.derive ?_) (ZT.derive rfl) (content_bound m hp hs hr.andE₁)
  rw [ZT.toZ_add]
  simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
  exact (_root_.add_zero _).symm

#print axioms extra_nonzero
#print axioms extra_lower

end TerminalLatticeSample

namespace TerminalIndexStack.BasisExponents

open TerminalLatticeSample (ratioList auxiliaryRange extraScale extra_nonzero extra_lower
  subst_auxiliaryRange subst_extraScale)

variable (a : Data 1) (L r : PTm 1)

def gammaRange :=
  let side (P : PTm 1) := auxiliaryRange L P a.classes a.coordinates a.columns a.group r
  side a.conjugate ⋏ side a.original

def gammaScale :=
  let side (P : PTm 1) :=
    extraScale L a.degree P a.classes a.coordinates a.columns a.group r a.filling a.rows
  multiply (side a.conjugate) (side a.original)

theorem gamma_nonzero {Δ : List (Fm PTm 1)} :
    Δ ⊢[PRAAx] nonzero (gammaScale a L r) :=
  (value_multiply two _ _ prime_two (extra_nonzero _ _ _ _ _ _ _ _ _ _)
    (extra_nonzero _ _ _ _ _ _ _ _ _ _)).andE₁

theorem gamma_bound (A B X Y C : PTm 1) (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] (gammaRange a L r).subst (fun _ => x)) :
    Γ ⊢[PRAAx] zle (-value p (scalarAt (gammaScale a L r) x))
      ((computed a L A B X Y r C p x).gammaExponent a p x) := by
  let M := scalarAt (a.basisCut (ratioList a L A B X Y) r C) x
  have hs : Γ ⊢[PRAAx] stores M zero (scalarAt L x) := by
    simp only [M,scalarAt,Data.basisCut,ratioList,subst_append]
    exact stores_append _ (stores_append _ (stores_append _ (stores_self _)))
  simp only [gammaRange,gammaScale,scalarAt,Fm.subst_and,subst_auxiliaryRange,
    subst_multiply,subst_extraScale] at hr ⊢
  exact (negated_product hp
    (extra_lower _ (scalarAt a.degree x) _ _ _ _ _ _ (scalarAt a.filling x)
      (scalarAt a.rows x) (scalarAt a.support x) hp hs hr.andE₁)
    (extra_lower _ (scalarAt a.degree x) _ _ _ _ _ _ (scalarAt a.filling x)
      (scalarAt a.rows x) (scalarAt a.support x) hp hs hr.andE₂)).andE₂

#print axioms gamma_nonzero
#print axioms gamma_bound

end TerminalIndexStack.BasisExponents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
