import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMarkedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMarkedFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSepticCoefficient
import IPRADerivations.Algebra.DividedPowers.DescendedMarkedChange
import IPRADerivations.Algebra.DividedPowers.CommonSepticCurves

/-! # Ordinary theta comparison at seven from a common fourth-root chart

Given T⁴ = −7 and η⁴ = −1, compute both curves, relative speed
and Gaussian corrections. Take the unique normalized square root
of the multiplier by an internal power, with no precision loss.
The final argument X may be a nonunit. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
open ModularArithmetic (recoveryExponent)
open LeanProofs.IPRA.PTm (num)
open TableRing
open BertrandCertificate (prime_7)
open ModularArithmetic (primePowerInverse prime_power_inverse odd_power)
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_seven_series (k F R S X d T η : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 7) k) F))
    (root :
      let q := pw (num 7) k
      let ρ := coeffPower q F R S T two
      Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐
        coeffScale q F (num 7) (coeffScale q F (pred q) (coeffUnit q F R S)))
    (eta :
      let hq := le_trans (prime_7 (Γ := Γ) (n := n)).andE₁ (le_base_pw hk)
      let c : TableContext Γ := ⟨pw (num 7) k,F,R,S,succ d,hq,hF,hR⟩
      constantTable c η ^ 4 = -1) :
    let p : PTm n := num 7
    let q := pw p k
    let hq := le_trans (prime_7 (Γ := Γ) (n := n)).andE₁ (le_base_pw hk)
    let c : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    let L := coeffScale q F
    let P := coeffPower q F R S
    let M := coeffMul q F R S
    let ρ := P T two
    let W := halfComplement q F R S ρ
    let t := coeffAdd q F (coeffUnit q F R S) W
    let r := M η W
    let K := M (P η two) ρ
    let v := squareLift q F R S ρ (L (pred q) (L two ρ)) (primePowerInverse p k (num 32)) (k*two)
    let A := M (M (P η (num 3)) T) v
    let a := ramifiedSepticCoefficient k F R S ρ
    let H := L (pred q) K
    let h := M ρ (septicWeight q F R S ρ)
    let Z := jetRescale q F R S (succ d)
    let Y := curveSeries p k F R S X d
    let D := 1 + constant c t * ofJet c (Z X (translatedX p k F R S d a))
    ofJet c (Z r (Y A H)) = ofJet c (Y a h) * jetPow c D (recoveryExponent p k (succ d) two) := by
  intro p q hq c L P M ρ W t r K v A a H h Z Y D
  have hp : Γ ⊢[PRAAx] prime p := prime_7
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := (div_mod_unique (z := succ (succ (succ (succ (succ two))))) (q := succ two)
      (r := one) (K' := one) (by ipra_ring) (le_refl two)).andE₂
  have inv := prime_power_inverse p k (num 32) hp hk
    (.impI (not_dvd_num 32 7 (by decide) (by decide) (.eqRefl _) .hyp0))
  have full := odd_power p k odd
  obtain ⟨sq,curve,old,align⟩ := common_septic_curves c T η _ k full inv
    (dvd_self' (Common.pos_of_one_le (table_modulus_pos c))) root eta
  obtain ⟨change,balance⟩ := descended_marked_change c ρ a A K η full sq curve old eta align
  refine marked_curve_factor p k F R S X d a A r h H hp hk odd hF hR D ?_
  refine marked_curve_series_table p k F R S X d a A t r h H hp hq hF hR odd change ?_
  change 2 * (constantTable c h - constantTable c r ^ 2 * constantTable c H) =
    -(tableScalar c (num 7) * constantTable c t)
  rw [table_scalar_num]
  norm_num
  exact balance

#print axioms marked_seven_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
