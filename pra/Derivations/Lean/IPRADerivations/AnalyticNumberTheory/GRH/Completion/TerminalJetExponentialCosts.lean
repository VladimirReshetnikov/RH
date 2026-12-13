import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialUnits

/-! Add the root exponents and deductions using the multiplicities of
the same finite product of determinant units. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open SpreadCodedPAdicIntegrality (sDivisible)
open TerminalJetDivisibility (degreeExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (A E H K R T : PTm 2)

def total (m y : PTm n) := ap2 (sumF (K*R)) m y
ipra_subst total

def costs (I m y : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  le (inst2 R (var 0) (Syn.shift y)) (Syn.shift I*inst2 T (var 0) (Syn.shift y)))

private theorem total_step (I i y : PTm n)
    (ih : Γ ⊢[PRAAx] le (total K R i y) (I*total K T i y))
    (h : Γ ⊢[PRAAx] le (inst2 R i y) (I*inst2 T i y)) :
    Γ ⊢[PRAAx] le (total K R (succ i) y) (I*total K T (succ i) y) := by
  unfold total at ih ⊢
  have r := sum_succ' (Γ := Γ) (K*R) i y
  have t := sum_succ' (Γ := Γ) (K*T) i y
  simp only [inst2,PTm.subst_mul] at r t h
  refine le_congr r.eqSymm ?_ (add_le_add₂ ih (mul_le_mul_left (inst2 K i y) h))
  unfold inst2
  ipra_lc -𝔞 I*natEq t

theorem total_bound (I m y : PTm n) (h : Γ ⊢[PRAAx] costs R T I m y) :
    Γ ⊢[PRAAx] le (total K R m y) (I*total K T m y) := by
  ipra_induct_upto m using [subst_total]
  · exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih,hi] using [subst_total]
    exact total_step K R T _ _ _ ih (h.allOpen.wk.wk.impE hi)

theorem determinant_estimate (p D I C d N L m y w x z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] scales p D I C)
    (hc : Γ ⊢[PRAAx] costs R T I m y)
    (data : Γ ⊢[PRAAx] units A E H p m y)
    (hx : Γ ⊢[PRAAx] nonzero x)
    (hz : Γ ⊢[PRAAx] sDivisible p (degreeExponent p L N d) z)
    (eq : Γ ⊢[PRAAx] directionIdentity p D d (total K R m y) w (determinantProduct A H K m y) x z) :
    Γ ⊢[PRAAx] weightedEstimate p D I C d N L w (total K T m y) x :=
  charged_bound _ _ _ _ _ _ _ _ _ _ _ _ _ hp h (total_bound K R T _ _ _ hc)
    (determinant_unit A E H K _ _ _ hp data) hx hz eq

#print axioms total_bound
#print axioms determinant_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
