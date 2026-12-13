import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialNetwork

/-! One price for every monomial, including mixed ones. Each source
row contributes its cost and surcharge times its exponent. The
chosen row on the partner side contributes once. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)
open TerminalNullChoice (neighborCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def priceBody : PTm 2 :=
  entry (fstT (var 1)) (var 0) *
    (entry (fstT (sndT (var 1))) (var 0) + sndT (sndT (var 1)))

def monomialPrice (C h Z u : PTm n) := ap2 (sumF priceBody) h (pairT C (pairT Z u))
ipra_subst monomialPrice

theorem price_term (C h Z u i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] le (entry C i * (entry Z i+u)) (monomialPrice C h Z u) := by
  refine le_congr ?_ (.eqRefl _) (term_le_sum priceBody (x := pairT C (pairT Z u)) hi)
  ipra_eval [priceBody,subst_entry]

def Site.priceWord (x : Site n) (p D S m J N h : PTm n) :=
  commonCosts p D S (formTable (packet p D S) (x.tests p D S m h) h x.edges)
    h x.edges (x.fees p J N h)

def Site.couplingPrice (x y : Site n) (p D S m J N h h' C j I R : PTm n) :=
  monomialPrice C h (x.priceWord p D S m J N h) (R * neighborCharge x.mark y.mark I h) +
    (y.cost p D S m J N h' j + R * neighborCharge y.mark x.mark I h')

theorem price_of_pure (x y : Site n) (p D S m J N e h h' C i j I R : PTm n)
    (hC : Γ ⊢[PRAAx] pureAt C h (pw p e) i)
    (paid : Γ ⊢[PRAAx] x.pays y p D S m J N e h h' i j I R) :
    Γ ⊢[PRAAx] le (pw p J) (x.couplingPrice y p D S m J N h h' C j I R) := by
  refine le_trans paid (add_le_add₂ ?_ (le_refl _))
  exact le_congr (congrMul hC.andE₂.andE₁ (.eqRefl _)) (.eqRefl _)
    (price_term C h (x.priceWord p D S m J N h) _ i hC.andE₁)

theorem network_coefficient_price (p D S H m J N U M K A B E r Q s a h h' C j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (degree : Γ ⊢[PRAAx] totalDegree C h ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') :
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r (entry (entry A a) s)
    Γ ⊢[PRAAx] multiple p D (couplingCoefficient p D S H C
      (x.liftRows p D S H m J N h) (y.liftRows p D S H m J N h') h j m) ⋎
      le (pw p J) (x.couplingPrice y p D S m J N h h' C j I R) := by
  intro x y
  have d := network_coupling p D S H m J N U M K A B E r Q s a h h' C j I R
    hp hD perm limited hs ha hr degree hj
  ipra_cases d as [v,b]
  · exact .orI₁ v
  · exact .orI₂ (price_of_pure x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.andE₁ b.andE₂.andE₂)

#print axioms price_term
#print axioms price_of_pure
#print axioms network_coefficient_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
