import IPRADerivations.Algebra.DividedPowers.RamifiedSampleAction
import IPRADerivations.Algebra.DividedPowers.TranslatedRationalAction
import IPRADerivations.Algebra.DividedPowers.JetPolynomialTest

/-! # Ramified quadratic actions from a rational map on the cubic

The two differential identities can be supplied after evaluation on
the curve, or checked on the indeterminate in the ordinary jet ring.
Both routes compute the same type of action at the padded length. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt subst_weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients TableRing OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticSample (p d S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) : TableContext Γ :=
  let t := ramifiedPadding p
  let k := d+d+t
  let q := pw p k
  have hk : Γ ⊢[PRAAx] le one k := le_trans (le_trans hd (le_add_right d d)) (le_add_right (d+d) t)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw hk)
  ⟨q, two, weightedRoot q (pred q) p, S, d+t, hq, Common.one_le_two,
    weighted_root_lt q (pred q) two p (le_trans Common.one_le_two hq) Common.one_le_two⟩

variable [Coefficients]

def quadraticRationalAction (p d S a m A B C : PTm n) :=
  let t := ramifiedPadding p
  let q := pw p (d+d+t)
  polynomialMapAction q two (weightedRoot q (pred q) p) S (d+t) a m A B C

omit [Coefficients] in
ipra_subst quadraticRationalAction [subst_polynomialMapAction,subst_ramifiedPadding,subst_weightedRoot,pw]

/-- Two constant rows and two differential identities suffice at the indeterminate. -/
def quadraticPolynomialTest (p d S a A B C : PTm n) :=
  let t := ramifiedPadding p
  let q := pw p (d+d+t)
  let R := weightedRoot q (pred q) p
  entry A zero ≐ coeffZero q two ⋏ entry B zero ≐ coeffUnit q two R S ⋏
    jetPolynomialTest q two R S (d+t) a (basis q two one) A B C

omit [Coefficients] in
ipra_subst quadraticPolynomialTest [subst_ramifiedPadding,subst_weightedRoot,subst_entry,subst_coeffZero,
  subst_coeffUnit,subst_jetPolynomialTest,subst_basis,pw]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem quadratic_action_of_curve_polynomial (p d S a m A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hd : Γ ⊢[PRAAx] le one d)
    (rows : let c := quadraticSample p d S hp hd
      Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q two ⋏ entry B zero ≐ coeffUnit c.q two c.R S)
    (cert : let c := quadraticSample p d S hp hd
      curvePolynomialCertificate c a (coeffZero c.q two) (basis c.q two one) m A B C) :
    Γ ⊢[PRAAx] quadraticActionTest p d S a (quadraticRationalAction p d S a m A B C) := by
  let c := quadraticSample p d S hp hd
  exact translated_rational_action p (d+d+ramifiedPadding p) two c.R S c.N a (basis c.q two one)
    m A B C hp c.hq c.hF c.hR (le_trans hd (le_add_right d (ramifiedPadding p))) odd
    rows.andE₁ rows.andE₂ cert

theorem quadratic_action_of_jet (p d S a A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hd : Γ ⊢[PRAAx] le one d)
    (test : Γ ⊢[PRAAx] quadraticPolynomialTest p d S a A B C) :
    Γ ⊢[PRAAx] quadraticActionTest p d S a
      (quadraticRationalAction p d S a (d+ramifiedPadding p) A B C) := by
  let c := quadraticSample p d S hp hd
  have cert := (jet_polynomial_test_iff c a (basis c.q two one) A B C).1 test.andE₂.andE₂
  exact quadratic_action_of_curve_polynomial p d S a c.N A B C hp odd hd
    (.andI test.andE₁ test.andE₂.andE₁)
    (curve_polynomial_of_jet c a (coeffZero c.q two) (basis c.q two one) A B C
      (le_trans hd (le_add_right d (ramifiedPadding p))) cert)

#print axioms quadratic_action_of_curve_polynomial
#print axioms quadratic_action_of_jet

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
