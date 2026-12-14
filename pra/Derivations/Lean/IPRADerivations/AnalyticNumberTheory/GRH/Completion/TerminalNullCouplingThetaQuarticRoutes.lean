import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierProjection

/-! # A period-five network in the quartic algebra at three

Compute the matrix and weights from the labels and routing. The
coefficient algebra here has nilpotents, so the argument uses
separation of powers in place of a field hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse subst_primePowerInverse)
open Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num)
open ModularArithmetic (frameInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quartic_routes (s t Q b m K E A B r : PTm n)
    (inj : Γ ⊢[PRAAx] distinctResidues (num 5) Q K)
    (labels : Γ ⊢[PRAAx] labelRoutes (num 3) (num 5) Q K E A r)
    (perm : Γ ⊢[PRAAx] routes A B Q r) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let D := inertDegree p
    let F := two*(two*D)
    let T := quarticRelation p p D s (pred p * primePowerInverse p one two)
    let Z := quarticFifth p p D one s t
    let M := fourierForms p F T t Z H Q b m K (frameInverse p H one)
    Γ ⊢[PRAAx] gramRoutes p F T t Q b m E A r M (fourierWeights H b m (H*(one*one))) ((b*m)*H) := by
  intro p H D F T Z M
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have pos := le_trans Common.one_le_two hp.andE₁
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hF := le_trans Common.one_le_two (doubled_degree _ (le_trans Common.one_le_two hJ))
  have root := quartic_separation (Γ := Γ) p one s t (le_refl _) (pw_one p).eqSymm
  have hH : Γ ⊢[PRAAx] le one H := num_le (a := 1) (b := 5) (by decide)
  have unit : Γ ⊢[PRAAx] neg (dvd p H) :=
    .impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have h1 : Γ ⊢[PRAAx] neg (dvd p one) :=
    .impI (not_dvd_num 1 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  exact fourier_resolution p F T t Z H Q b m K E A B r H H one hp hF
    (double_relation_lt _ _ _ pos) perm
    (.andI hH (.andI root (.andI inj (.andI labels (.andI (.eqRefl _) (.andI unit h1))))))

#print axioms quartic_routes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
