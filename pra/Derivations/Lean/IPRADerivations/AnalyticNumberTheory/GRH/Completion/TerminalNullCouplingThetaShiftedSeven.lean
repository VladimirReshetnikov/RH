import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMarkedSevenSeries
import IPRADerivations.Algebra.DividedPowers.ShiftedPower

/-! # Full marked series comparison in a computed algebra at seven

Choose a monic packet of degree 24. The two roots required by
the change of mark are computed in this packet at any positive
precision. The rescaling parameter is its twelfth root of −7. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_parameter_seven (k S N : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 7
    let q := pw p k
    let D : PTm n := num 12
    let F := two*D
    let R := shiftedRelation q p D (pred q)
    let X := shiftedParameter q p D S (pred q)
    let hq := le_trans (prime_7 (Γ := Γ) (n := n)).andE₁ (le_base_pw hk)
    let hD := num_le (Γ := Γ) (n := n) (a := 1) (b := 12) (by decide)
    let hF := le_trans Common.one_le_two (doubled_degree D hD)
    let hR := shifted_relation_lt q p D (pred q) (le_trans Common.one_le_two hq)
    let c : TableContext Γ := ⟨q,F,R,S,N,hq,hF,hR⟩
    constantTable c X ^ 12 = -7 := by
  intro p q D F R X hq hD hF hR c
  have root := shifted_parameter_power q p D S (pred q) hq hD
  simpa using constant_negative_power c X 12 7 root

theorem computed_seven_series (k S d : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 7
    let q := pw p k
    let m : PTm n := num 12
    let F := two*m
    let R := shiftedRelation q p m (pred q)
    let X := shiftedParameter q p m S (pred q)
    let γ := MonicBasis.basis q F one
    let j := primePowerInverse p k (num 32)
    let i := imaginaryLift q F R S γ X j (m*k)
    let η := eighthLift q F R S i j k
    let T := coeffPower q F R S X (num 3)
    let hq := le_trans (prime_7 (Γ := Γ) (n := n)).andE₁ (le_base_pw hk)
    let hm := num_le (Γ := Γ) (n := n) (a := 1) (b := 12) (by decide)
    let hF := le_trans Common.one_le_two (doubled_degree m hm)
    let hR := shifted_relation_lt q p m (pred q) (le_trans Common.one_le_two hq)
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
  intro p q m F R X γ j i η T hq hm hF hR c L P M ρ W t r K v A a H h Z Y D
  have hγ : constantTable c γ ^ 2 = constantTable c X - 1 := constant_shifted_square c γ
  obtain ⟨root,eta,_,_⟩ := seven_extension_roots c γ X k rfl hk (Common.one_le_succ d)
    hγ (shifted_parameter_seven k S (succ d) hk)
  exact marked_seven_series k F R S X d T η hk hF hR root eta

#print axioms shifted_parameter_seven
#print axioms computed_seven_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
