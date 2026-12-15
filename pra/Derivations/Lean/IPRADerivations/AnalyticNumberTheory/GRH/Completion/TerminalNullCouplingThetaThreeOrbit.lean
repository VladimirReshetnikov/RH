import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticSeparation

/-! # Scalar recovery for the five Fourier rows at three

The computation of the scalar only needs the cyclic packet of width
five. The equality takes place in the degree-32 extension at every
positive precision, both for a single copy and for the entire matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse prime_power_inverse subst_primePowerInverse)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_trace_inputs (k s z : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let T := quarticRelation q p D s (pred q * primePowerInverse p k two)
    let Z := quarticFifth q p D k s z
    (Γ ⊢[PRAAx] le two q) ∧ (Γ ⊢[PRAAx] le one F) ∧ (Γ ⊢[PRAAx] lt T (pw q F)) ∧
    (Γ ⊢[PRAAx] prime (num 5 : PTm n)) ∧ (Γ ⊢[PRAAx] separatedPowers q F T z Z (num 5)) ∧
    (Γ ⊢[PRAAx] rem (num 4 * primePowerInverse p k (num 4)) q ≐ one) := by
  intro p q D F T Z
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hF := le_trans Common.one_le_two (doubled_degree _ (le_trans Common.one_le_two hJ))
  have inv := prime_power_inverse p k (num 4) hp hk
    (.impI (not_dvd_num 4 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  exact ⟨hq,hF,double_relation_lt _ _ _ (le_trans Common.one_le_two hq),
    prime_num 5 2 (by decide) (by decide) (by decide),quartic_separation q k s z hk (.eqRefl _),
    (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans inv⟩

def threeOrbitScalar (f : PTm 2) (k d L t K a w c y i : PTm n) :=
  let q := pw (num 3) k
  traceScalar q (num 4) (primePowerInverse (num 3) k (num 4))
    (entry (cyclicProduct f q d L t (num 5) K a w c y) i)
ipra_subst threeOrbitScalar [subst_traceScalar,subst_primePowerInverse,subst_entry,subst_cyclicProduct,pw]

theorem three_orbit_scalar (f : PTm 2) (k s z d L t K a w c y i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let T := quarticRelation q p D s (pred q * primePowerInverse p k two)
    let Z := quarticFifth q p D k s z
    Γ ⊢[PRAAx] entry (fourierProduct f q F T z Z d L t (num 5) K a w c y) i ≐
      scalarVector q F (threeOrbitScalar f k d L t K a w c y i) (unit (monicPacket q F T z)) := by
  intro p q D F T Z
  obtain ⟨hq,hF,hT,hm,hz,inv⟩ := three_trace_inputs k s z hk
  exact cyclic_fourier_product f q F T z Z d L t (num 4) K a w c y _ i hq hF hT hm hc hL hz inv hi

def threeGridScalar (f : PTm 2) (k d L t K a w y i : PTm n) :=
  let q := pw (num 3) k
  traceScalar q (num 4) (primePowerInverse (num 3) k (num 4))
    (entry (cyclicGrid f q d L t (num 5) K a w y) i)
ipra_subst threeGridScalar [subst_traceScalar,subst_primePowerInverse,subst_entry,subst_cyclicGrid,pw]

theorem three_grid_scalar (f : PTm 2) (k s z d L t K a w y i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let T := quarticRelation q p D s (pred q * primePowerInverse p k two)
    let Z := quarticFifth q p D k s z
    Γ ⊢[PRAAx] entry (fourierGrid f q F T z Z d L t (num 5) K a w y) i ≐
      scalarVector q F (threeGridScalar f k d L t K a w y i) (unit (monicPacket q F T z)) := by
  intro p q D F T Z
  obtain ⟨hq,hF,hT,hm,hz,inv⟩ := three_trace_inputs k s z hk
  exact cyclic_grid_scalar f q F T z Z d L t (num 4) K a w y _ i hq hF hT hm hL hz inv hi

#print axioms three_trace_inputs
#print axioms three_grid_scalar
#print axioms three_orbit_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
