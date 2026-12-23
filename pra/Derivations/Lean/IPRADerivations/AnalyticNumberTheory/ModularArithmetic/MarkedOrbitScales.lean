import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MarkedOrbitFibers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportCodes
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RatioFiberProducts

/-! # Product of the scalar factors attached to marked orbits

The numerator exponent groups the marked class-one sites by their
representative. Every slot uses the same denominator exponent, even
if its numerator exponent is zero. A positive payload changes the
data at a marked site without changing the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ClassOneMarks (coversMarks liveSite liveMask subst_liveSite marked_mono markedBody markedCount)
open OppositeOrder (opposite opposite_unit)
open ReducedResidues (dyadicMarks subst_dyadicMarks)
open ReducedResidues.UnitOrbit (address bounded)
open RationalPrimeValuation (ratio subst_ratio)
open RationalFiniteProduct (product subst_product)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dyadic_covers_supported (p q e D V : PTm n) :
    Γ ⊢[PRAAx] coversMarks q D (dyadicMarks p D) (supportTable p q e D (oriented p D V)) := by
  unfold coversMarks
  ipra_enter [hs] using [subst_dyadicMarks,subst_supportTable,subst_oriented]
  ipra_scope s sh Δ shifting [p,q,e,D,V]
  unfold liveSite liveMask
  ipra_rcases eq_or_ne (entry (dyadicMarks p' D') s) zero as off | onSite with [hs]
  · exact mul_eq_zero_of_right ((supported_code_at p' q' e' D' V' s hs).eqTrans
      (mul_eq_zero_of_right (mul_eq_zero_of_left off)))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne onSite))

theorem marked_eq (p q e D V : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (positive : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi D)) ⟶
      neg (entry (Syn.shift V) (var 0) ≐ zero))) :
    Γ ⊢[PRAAx] markedCount q D (supportTable p q e D (oriented p D V)) ≐
      markedCount q D (dyadicMarks p D) :=
  le_antisymm (marked_mono (dyadic_covers_supported _ _ _ _ _))
    (marked_mono (supported_covers_dyadic _ _ _ _ _ he positive))

def scaleBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let p := fstT a
  ratio p (fstT b * multiplicity p (fstT (sndT a)) (sndT (sndT a)) (var 0)) (sndT b)

def scales (p q D K u : PTm n) :=
  product scaleBody (phi D) (pairT (pairT p (pairT q D)) (pairT K u))
ipra_subst scales [subst_product,phi,subst_ap2]

theorem scale_at (p q D K u i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaleBody i (pairT (pairT p (pairT q D)) (pairT K u)) ≐
      ratio p (K*multiplicity p q D i) u := by
  ipra_eval [scaleBody,subst_ratio,subst_multiplicity]

theorem scale_product {p D : PTm n} (q K u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    Γ ⊢[PRAAx] scales p q D K u ≐ ratio p (K*markedCount q D (dyadicMarks p D)) (phi D*u) := by
  let X := pairT p (pairT q D)
  refine RationalRatioPowers.grouped_product scaleBody markedBody (address penalty) p (phi D) (phi D)
    (pairT X (pairT K u)) (weights p q D) (inputs p q D) K u hp
    (bounded penalty X hD (opposite_unit cop (opposite p D hD))) ?_
  unfold X
  ipra_enter [_hi] using [subst_inputs,subst_weights,phi,subst_ap2]
  exact scale_at _ _ _ _ _ _

#print axioms dyadic_covers_supported
#print axioms marked_eq
#print axioms scale_at
#print axioms scale_product

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
