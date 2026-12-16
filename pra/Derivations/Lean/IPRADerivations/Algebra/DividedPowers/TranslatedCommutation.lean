import IPRADerivations.Algebra.DividedPowers.TranslatedInitial
import IPRADerivations.Algebra.FiniteSeries.ActionComposition
import IPRADerivations.Algebra.FiniteSeries.EvaluationDescent
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear

/-! # Two actions on the translated coordinate commute modulo `p`

If `f` and `g` realize the speeds `r` and `s` on the translated
coordinate `Y`, both compositions realize the speed `r·s = s·r`
(`rescale_action_composition`), so `(g∘f)(Y) = (f∘g)(Y)`. The descent
`eval_descent` turns this into an identity of the rows of the two
compositions modulo `p`, below the precision exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open WeightedMangoldt (pw_lt_exp)
open HeckeColengthResidueSums (scalarVector)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime power with positive exponent is at least two. -/
theorem prime_power_two (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt zero k) :
    Γ ⊢[PRAAx] le two (pw p k) :=
  le_congr (.eqRefl _) (.eqRefl _) (lt_congr (pw_zero p) (.eqRefl _) (pw_lt_exp hp.andE₁ hk))

/-- Two actions realized on the translated coordinate commute modulo `p` in every row
`m ≤ d < k`. -/
theorem translated_commute (p k D R S d a r s f g m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hf : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) r (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let u := coeffUnit q D R S
    let ev := evalJet q D R S d (succ d)
    Γ ⊢[PRAAx] scalarVector p D one (coeffMul q D R S u (entry (ev f g) m)) ≐
      scalarVector p D one (coeffMul q D R S u (entry (ev g f) m)) := by
  intro q u ev
  have hq : Γ ⊢[PRAAx] le two q := prime_power_two p k hp (lt_of_le_of_lt (zero_le d) hdk)
  have pos := le_trans Common.one_le_two hq
  let Y := translatedCoordinate p k D R S d a
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  have fg := rescale_action_composition q D R S d Y r s f g hq hD hR init.andE₁ hf hg
  have gf := rescale_action_composition q D R S d Y s r g f hq hD hR init.andE₁ hg hf
  have comm : Γ ⊢[PRAAx] ev Y (ev f g) ≐ ev Y (ev g f) :=
    fg.eqSymm.eqTrans ((jet_rescale_congr _ _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hD)
      (.eqRefl _)).eqTrans gf)
  exact eval_descent p k D R S d Y (ev f g) (ev g f) m hp hd hdk hD hR init.andE₁ init.andE₂ div fix
    comm hm

#print axioms prime_power_two
#print axioms translated_commute

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
