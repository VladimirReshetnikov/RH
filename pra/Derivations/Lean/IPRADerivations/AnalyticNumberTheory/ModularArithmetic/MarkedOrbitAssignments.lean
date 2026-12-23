import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MarkedOrbitFibers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportCodes

/-! # Transport data from the chosen addresses of marked orbits

Where either orientation has a nonzero code, the chosen address
has positive multiplicity in the class-one product. This works
for arbitrary payloads, including zero on some orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ModularArithmetic (negativePower subst_negativePower)
open ReducedResidues (invariantUnder label dyadicMarks dyadic_mark_bit oppositeCodes
  opposite_codes_at unit_action_of_coprime)
open ReducedResidues.UnitOrbit (assign subst_assign assign_fixed assign_at idempotent)
open OppositeOrder (opposite opposite_unit)
open OddPowerPeriod (width)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q e D V s : PTm n}

def chosenValues (f : PTm 2) (p q D x : PTm n) :=
  assign penalty f D (negativePower p D one) (pairT p (pairT q D)) x
ipra_subst chosenValues [subst_assign,subst_negativePower]

theorem chosen_values_at (f : PTm 2) (p q D x s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (chosenValues f p q D x) s ≐ inst2 f (chosen p q D s) x :=
  assign_at penalty f D (negativePower p D one) (pairT p (pairT q D)) x s hs

theorem chosen_values_fixed (f : PTm 2) (q x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    Γ ⊢[PRAAx] invariantUnder D (negativePower p D one) (chosenValues f p q D x) :=
  assign_fixed penalty f (pairT p (pairT q D)) x hD (opposite_unit cop (opposite p D hD))

theorem supported_multiplicity (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (div : Γ ⊢[PRAAx] dvd q D) (span : Γ ⊢[PRAAx] dvd (two*width p) D)
    (hs : Γ ⊢[PRAAx] lt s (phi D))
    (used : Γ ⊢[PRAAx] neg (entry (supportTable p q e D (oriented p D V)) s ≐ zero)) :
    Γ ⊢[PRAAx] le one (multiplicity p q D (chosen p q D s)) := by
  have code := supported_code_at p q e D V s hs
  have keep : Γ ⊢[PRAAx] support p q e (label D s) ≐ one := .orE
    (support_bit p q e (label D s))
    (.botE _ (used.wk.impE (code.wk.eqTrans (mul_eq_zero_of_left .hyp0)))) .hyp0
  have flag : Γ ⊢[PRAAx] entry (dyadicMarks p D) s ≐ one := .orE
    (dyadic_mark_bit p D s hs)
    (.botE _ (used.wk.impE (code.wk.eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_left .hyp0))))) .hyp0
  have site := chosen_marked hD cop div span hs keep flag
  exact positive_at site.andE₁ site.andE₂
    (idempotent penalty (pairT p (pairT q D)) hD (opposite_unit cop (opposite p D hD)) hs)

theorem opposite_multiplicity (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (div : Γ ⊢[PRAAx] dvd q D) (span : Γ ⊢[PRAAx] dvd (two*width p) D)
    (hs : Γ ⊢[PRAAx] lt s (phi D))
    (used : Γ ⊢[PRAAx] neg (entry (oppositeCodes p D (supportTable p q e D (oriented p D V))) s ≐ zero)) :
    Γ ⊢[PRAAx] le one (multiplicity p q D (chosen p q D s)) := by
  have ht := (unit_action_of_coprime hD (opposite_unit cop (opposite p D hD)) hs).andE₁
  have read := opposite_codes_at p D (supportTable p q e D (oriented p D V)) s hs
  ipra_rw [(chosen_shift q hD cop hs).eqSymm] using [subst_multiplicity]
  exact supported_multiplicity (e := e) (V := V) hD cop div span ht
    (.impI (used.wk.impE (read.wk.eqTrans .hyp0)))

#print axioms chosen_values_at
#print axioms chosen_values_fixed
#print axioms supported_multiplicity
#print axioms opposite_multiplicity

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
