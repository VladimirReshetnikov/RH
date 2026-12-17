import IPRADerivations.Algebra.DividedPowers.CurvePrecision
import IPRADerivations.Algebra.DividedPowers.CurveActionRestriction
import IPRADerivations.Algebra.FiniteSeries.ProjectModulus
import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit

/-! # A curve action at a lower precision and a shorter length

`projectedCurveAction p k D I J R S U T d a P b g` has two parts: the identity
`Y(Pt) = g(Y)` for the translated coordinate at precision `p^k` and length
`d`, and conditions on the series `g` reduced modulo `p`.

Let `φ` be the reduction of the packet modulo `p^j`, `1 ≤ j ≤ k`, a coefficient
homomorphism given by `projectBody` with data `(p^j, D)`. Then the action
passes to precision `j` (`curve_action_precision`): the identity by
`realization_precision`, and the conditions modulo `p` because reducing
modulo `p^j` first does not change a reduction modulo `p`
(`project_jet_modulus_at`).

With `curve_action_shorter` the length may be shortened at the same time
(`curve_action_shorter_precision`). So an action established at one long
length and high precision gives the action at every shorter length and lower
precision, for the reduced packet, curve, multiplier and series. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
/-- The arithmetic of two powers `p^j ∣ p^k` that the change of precision uses. -/
private theorem power_facts (p j k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le two (pw p k) ⋏ le two (pw p j) ⋏
      rem (pred (pw p k)) (pw p j) ≐ pred (pw p j) ⋏ pw p j ≐ p * quo (pw p j) p := by
  have h2 := hp.andE₁
  have posp := le_trans Common.one_le_two h2
  have pp := Common.pos_of_one_le posp
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw (le_trans hj hjk))
  have hQ : Γ ⊢[PRAAx] le two (pw p j) := le_trans h2 (le_base_pw hj)
  have dv : Γ ⊢[PRAAx] dvd (pw p j) (pw p k) := pw_dvd_pw pp hjk
  have dp : Γ ⊢[PRAAx] dvd p (pw p j) := dvd_congr_left (pw_one p) (pw_dvd_pw pp hj)
  exact .andI hq (.andI hQ (.andI
    (pred_rem_of_dvd (pw p j) (pw p k) (le_trans Common.one_le_two hQ) (le_trans Common.one_le_two hq) dv)
    (eq_of_dvd' pp dp)))

private theorem project_vanish_modulus (p Q F J N g M m : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (factor : Γ ⊢[PRAAx] Q ≐ p * M) (hJF : Γ ⊢[PRAAx] le J F)
    (van : Γ ⊢[PRAAx] jetVanish p J N (projectJet p J N g) m) :
    Γ ⊢[PRAAx] jetVanish p J N (projectJet p J N (jetMap projectBody N (pairT Q F) g)) m := by
  unfold jetVanish
  ipra_enter [hi,hs] with [hp,hQ,factor,hJF,van] using [subst_jetVanish,subst_projectJet,subst_jetMap]
  exact (project_jet_modulus_at _ _ _ _ _ _ _ _ hp hQ factor hJF hi).eqTrans
    (jet_vanish_at _ _ _ _ _ _ van hi hs)

variable [ModularCoefficients] [CoordinateCoefficients]

omit [CoordinateCoefficients] in
/-- A curve action at precision `p^k` gives the action at precision `p^j`, `1 ≤ j ≤ k`, for the
reduced packet, curve, multiplier and series. -/
theorem curve_action_precision (p j k D I J R S r s U T d a P b g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hr : Γ ⊢[PRAAx] lt r (pw (pw p j) D)) (hJD : Γ ⊢[PRAAx] le J D)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S (pw p j) D r s (pairT (pw p j) D))
    (h : Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a P b g) :
    Γ ⊢[PRAAx] projectedCurveAction p j D I J r s U T d
      (inst2 projectBody a (pairT (pw p j) D)) (inst2 projectBody P (pairT (pw p j) D)) b
      (jetMap projectBody (succ d) (pairT (pw p j) D) g) := by
  have facts := power_facts p j k hp hj hjk
  have hq := facts.andE₁
  have hQ := facts.andE₂.andE₁
  have hpred := facts.andE₂.andE₂.andE₁
  have factor := facts.andE₂.andE₂.andE₂
  have posp := le_trans Common.one_le_two hp.andE₁
  have posQ := le_trans Common.one_le_two hQ
  unfold projectedCurveAction at h ⊢
  dsimp only at h ⊢
  refine .andI (realization_precision projectBody p j k D R S D r s (pairT (pw p j) D) d a P g
    hp hjk hq hQ hpred hD hR hD hr hom h.andE₁) (.impI ?_)
  have hlt : (lt (succ I) (succ d) :: Γ) ⊢[PRAAx] lt (succ I) (succ d) := Prf.hyp0
  have both := h.andE₂.wk.impE hlt
  exact .andI
    (project_vanish_modulus p (pw p j) D J (succ d) g _ (succ I) posp.wk posQ.wk factor.wk hJD.wk both.andE₁)
    ((project_jet_modulus_at p (pw p j) D J (succ d) g _ (succ I) posp.wk posQ.wk factor.wk hJD.wk hlt).eqTrans
      both.andE₂)

/-- A curve action at length `d + t` and precision `p^k` gives the action at length `d` and
precision `p^j`, `1 ≤ j ≤ k`. -/
theorem curve_action_shorter_precision (p j k D I J R S r s U T d t a P b g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) (hjk : Γ ⊢[PRAAx] le j k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hr : Γ ⊢[PRAAx] lt r (pw (pw p j) D)) (hJD : Γ ⊢[PRAAx] le J D) (hd : Γ ⊢[PRAAx] le one d)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S (pw p j) D r s (pairT (pw p j) D))
    (h : Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T (d+t) a P b g) :
    Γ ⊢[PRAAx] projectedCurveAction p j D I J r s U T d
      (inst2 projectBody a (pairT (pw p j) D)) (inst2 projectBody P (pairT (pw p j) D)) b
      (jetMap projectBody (succ d) (pairT (pw p j) D) g) :=
  curve_action_precision p j k D I J R S r s U T d a P b g hp hj hjk hD hR hr hJD hom
    (curve_action_shorter p k D I J R S U T d t a P b g hp
      (power_facts p j k hp hj hjk).andE₁ hD hR hd h)

#print axioms curve_action_precision
#print axioms curve_action_shorter_precision

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
