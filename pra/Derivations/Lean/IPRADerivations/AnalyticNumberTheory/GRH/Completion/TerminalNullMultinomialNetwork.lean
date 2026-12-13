import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialCoupling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftNetwork

/-! The coefficient of the lifted coupling for an arbitrary degree
p^e exponent vector and a chosen row in the second block. Only a
pure power can need the alternative payment from the network. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def couplingCoefficient (p D S H A X Y N j m : PTm n) :=
  liftWeighted p D H A N (contraction p D S H A X Y N j m)
ipra_subst couplingCoefficient

theorem coupling_pure_multiple (p D S H e X Y A N i j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pureAt A N (pw p e) i)
    (v : Γ ⊢[PRAAx] multiple p D (liftPairing p D S H e X Y i j m)) :
    Γ ⊢[PRAAx] multiple p D (couplingCoefficient p D S H A X Y N j m) := by
  refine scalar_multiple _ _ _ _ _ hp (.orI₂ ?_)
  ipra_rw [contraction_pure p D S H e X Y A N i j m hp degree h] using [subst_multiple]
  exact v

theorem coupling_multiple (p D S H e X Y A N j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (v : Γ ⊢[PRAAx] multiple p D (liftPairing p D S H e X Y (lastPositive A N) j m)) :
    Γ ⊢[PRAAx] multiple p D (couplingCoefficient p D S H A X Y N j m) := by
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,pure] with [hp,degree,v]
  · exact scalar_multiple _ _ _ _ _ hp (.orI₁ div)
  · exact coupling_pure_multiple _ _ _ _ _ _ _ _ _ _ _ _ hp degree pure.andE₁ v

theorem network_coupling (p D S H m J N U M K A B E r Q s a h h' C j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (degree : Γ ⊢[PRAAx] totalDegree C h ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') :
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r (entry (entry A a) s)
    let i := lastPositive C h
    Γ ⊢[PRAAx] multiple p D (couplingCoefficient p D S H C
      (x.liftRows p D S H m J N h) (y.liftRows p D S H m J N h') h j m) ⋎
      (pureAt C h (pw p (entry E a)) i ⋏ multinomial C h ≐ one ⋏
        x.pays y p D S m J N (entry E a) h h' i j I R) := by
  intro x y i
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,pure]
    with [hp,hD,perm,limited,hs,ha,hr,degree,hj]
  · exact .orI₁ (scalar_multiple _ _ _ _ _ hp (.orI₁ div))
  · have u := (network_directions p D S H m J N U M K A B E r Q s a h h' i j I R
      hp hD perm limited hs ha hr pure.andE₁.andE₁ hj).andE₂.andE₂.andE₂
    ipra_cases u as [pay,v] with [hp,degree,pure]
    · exact .orI₂ (.andI pure.andE₁ (.andI pure.andE₂ pay))
    · exact .orI₁ (coupling_pure_multiple _ _ _ _ _ _ _ _ _ _ _ _ hp degree pure.andE₁ v)

#print axioms coupling_pure_multiple
#print axioms coupling_multiple
#print axioms network_coupling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
