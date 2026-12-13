import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice
import IPRADerivations.Core.SumTactics

/-! Separate the two charges in the price of a coupling. A unit of
frame cost contributes I powers of the finer root. A neighboring
row charged by p contributes W D powers. The source contribution
of each kind is weighted by the original monomial exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open TerminalNullChoice (neighborCharge)
open private degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private priceBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem price_body_at (C Z u i : PTm n) :
    Γ ⊢[PRAAx] inst2 priceBody i (pairT C (pairT Z u)) ≐ entry C i * (entry Z i + u) := by
  ipra_eval [priceBody,subst_entry]

theorem monomial_price_shift (C h Z u : PTm n) :
    Γ ⊢[PRAAx] monomialPrice C h Z u ≐ monomialPrice C h Z zero + totalDegree C h * u := by
  unfold monomialPrice totalDegree
  ipra_sum_lin on h [_hi]
  rw [degree_body_at]
  ipra_rw [price_body_at,price_body_at]
  ipra_ring

def gradedPrice (W D I C h Z Y b c : PTm n) :=
  I * (monomialPrice C h Z zero + Y) + (W*D) * (totalDegree C h * b + c)
ipra_subst gradedPrice [totalDegree]

theorem graded_price_bound (W D I C h Z Y b c : PTm n)
    (hI : Γ ⊢[PRAAx] le I D)
    (pay : Γ ⊢[PRAAx] le W (monomialPrice C h Z (W*b) + (Y + W*c))) :
    Γ ⊢[PRAAx] le (W*I) (gradedPrice W D I C h Z Y b c) := by
  ipra_rw [monomial_price_shift C h Z (W*b)] at pay
  unfold gradedPrice
  ipra_le 𝔞 I*sl pay + 𝔞 (W * (totalDegree C h * b + c))*sl hI

def Site.couplingGrade (x y : Site n) (p F S m J N h h' C j b D I : PTm n) :=
  gradedPrice (pw p J) D I C h (x.priceWord p F S m J N h) (y.cost p F S m J N h' j)
    (neighborCharge x.mark y.mark b h) (neighborCharge y.mark x.mark b h')

theorem Site.coupling_grade_bound (x y : Site n) (p F S m J N h h' C j b D I : PTm n)
    (hI : Γ ⊢[PRAAx] le I D)
    (pay : Γ ⊢[PRAAx] le (pw p J) (x.couplingPrice y p F S m J N h h' C j b (pw p J))) :
    Γ ⊢[PRAAx] le (pw p J * I) (x.couplingGrade y p F S m J N h h' C j b D I) :=
  graded_price_bound _ _ _ _ _ _ _ _ _ hI pay

#print axioms monomial_price_shift
#print axioms graded_price_bound
#print axioms Site.coupling_grade_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
