import IPRADerivations.Algebra.DividedPowers.ClearedCurve
import IPRADerivations.Algebra.DividedPowers.DerivativeRows
import IPRADerivations.Algebra.DividedPowers.CurveThetaJet
import IPRADerivations.Algebra.DividedPowers.WeightedThetaAddition

/-! # Addition and polynomial quotient on the cleared curve

Use the same derivative weights in the curve, its rescalings and
the Gaussian factor in the polynomial quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open TableRing Euler

variable [ModularCoefficients]

theorem translated_theta_addition (p k D R S d a b r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    let q := pw p k
    let c : TableContext Γ := ⟨q, D, R, S, succ d, hq, hD, hR⟩
    let H := clearedCurve p k D R S a b d
    let X := sequence readX (succ d) H
    let T := sequence readT (succ d) H
    let plus := coeffAdd q D r s
    let minus := coeffAdd q D r (coeffScale q D (pred q) s)
    let Z := jetRescale q D R S (succ d)
    let j := ofJet c
    let f z := j (Z z T)
    f plus * f minus = f r ^ 2 * f s ^ 2 * den (j (Z r X)) (j (Z s X)) := by
  intro q c H X T plus minus Z j f
  let G := curveHistory q D R S a b d
  let X₀ := derivativeMap p k D (succ d) (sequence readX (succ d) G)
  let T₀ := derivativeMap p k D (succ d) (sequence readT (succ d) G)
  have hx (z : PTm n) : j (Z z X) = j (Z z X₀) :=
    of_jet_congr c (jet_rescale_congr q D R S (succ d) (.eqRefl z) (derivative_map_X p k D d G).eqSymm)
  have ht (z : PTm n) : j (Z z T) = j (Z z T₀) :=
    of_jet_congr c (jet_rescale_congr q D R S (succ d) (.eqRefl z) (derivative_map_T p k D d G).eqSymm)
  unfold f
  rw [ht plus, ht minus, ht r, ht s, hx r, hx s]
  exact weighted_theta_addition ⟨q, D, R, S, d, hq, hD, hR⟩ derivativeFactor (pairT p k) a b r s
    (derivative_factor_initial _ _ hp hq) (fun U V => derivative_map_mul p k D R S (succ d) U V hp hD)

theorem translated_theta_quotient (p k F R S d a b z j m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (test :
      let q := pw p k
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a b z j m P (ofTable c (jetConst q F d e))) :
    let q := pw p k
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let H := clearedCurve p k F R S a b d
    let X := sequence readX (succ d) H
    let T := sequence readT (succ d) H
    let G := derivativeMap p k F (succ d) (gaussian q F R S (succ d) e)
    let J := ofJet c
    J (jetRescale q F R S (succ d) z T) = J (jetPower q F R S (succ d) T j) * J G *
      J (evalJet q F R S (succ (succ m)) (succ d) X P) := by
  intro q c H X T G J
  let raw := curveHistory q F R S a b d
  exact curve_theta_jet ⟨q, F, R, S, d, hq, hF, hR⟩ derivativeFactor (pairT p k)
    a b z j m P e X T (derivative_factor_initial p k hp hq)
    (derivative_product p k F R S (succ d) hp hF)
    (derivative_map_X p k F d raw) (derivative_map_T p k F d raw) hP test

#print axioms translated_theta_addition
#print axioms translated_theta_quotient

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
