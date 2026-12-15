import IPRADerivations.Algebra.DividedPowers.SepticSquareCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertCorrectionIndex
import IPRADerivations.Algebra.DividedPowers.SepticSquareOrbit
import IPRADerivations.Algebra.FiniteSeries.QuarticReturn
import IPRADerivations.Algebra.FiniteSeries.CyclicLinearReturn
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaObservedNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclotomicSites
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

/-! # The quartic network at period p²−1

Choose the multiplier before the order. At each positive order,
one root and one program serve every number of copies. Return each Taylor
coefficient to the weighted base before summing the cyclic powers.
Matching the global coefficient family is a separate condition. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.Cleared
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open ExponentialScales (inertDegree inert_degree inert_square)
open ModularArithmetic (primePowerInverse prime_power_inverse frameInverse base_divides_power)
open MinorSubst (volume)
open HeckeColengthResidueSums (scalarVector)
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open MonicCoefficients (quarticEmbedding quarticRetraction fourthRelation fourthReturn fourth_relation_lt
  fourth_linear_reduction fourthData fourth_split_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareNetwork (a : FamilyNetwork n) (p : PTm n) :=
  cyclotomicNetwork { a with p := p, edges := positiveGaps two a.r } (inertDegree p)

def squareTrace (a : FamilyNetwork n) (p b d S s u x : PTm n) : PTm n :=
  let q := pw p (d+d)
  let D := inertDegree p
  let z := squareNetwork a p
  let L := volume z.Q b z.m
  let R := weightedRoot q p u
  let y := fourthReturn q p D S s u (pred q * num 63)
  tracedSum (coeffChain logProgram quarticRetraction) q D R S d L z.Q D (ReducedResidues.labels D)
    (frameInverse p D one) (b*z.m) (D*(one*one)) (pairT x y)

def squareResult (a : FamilyNetwork n) (p b d S s u x C : PTm n) : PTm n × PTm n :=
  let q := pw p (d+d)
  let D := inertDegree p
  let F := two*(two*D)
  let z := squareNetwork a p
  let δ := pred q * num 63
  let P := fourthRelation q p D s u δ
  let r := residueRelation q p F P
  let y := fourthReturn q p D S s u δ
  let Λ := returnedTable (coeffChain quarticRetraction projectBody) p F d z.r (pairT y (pairT p D))
    (inertTable p F r zero z.r C (coeffUnit p F r zero))
  (Λ, squareTrace a p b d S s u x)

/-- Divisibility is tested on the curve in the full extension, before returning
the Taylor coefficients to the base. -/
def squareIndex (p d s t u β x : PTm n) :=
  let D := inertDegree p
  let F := two*(two*D)
  let k := d+d
  let q := pw p k
  let δ := pred q * num 63
  let P := fourthRelation q p D s u δ
  let X := MonicCoefficients.fourthParameter q p D s t u δ
  let a := TableRing.monicFourthRoot p k D s t u δ
  let Y := curveSeries p k F P t X d a (TableRing.quadraticWeight q F p β)
  septicWeightEquation p k F P t a (TableRing.quadraticWeight q F p β) ⋏
    correctionOrder logProgram q F x ⋏
    indexDivisible p F (succ d) (correctedSeries logProgram p k F P t X d Y x)

theorem septic_square_network {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    let p := (num p₀ : PTm n)
    let D := inertDegree p
    let F := two*(two*D)
    ∃ m : PTm n, (Γ ⊢[PRAAx] neg (rem m p ≐ zero)) ∧
      ∀ (d s t : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let u := pred q * primePowerInverse p k m
      let δ := pred q * num 63
      let R := weightedRoot q p u
      let P := fourthRelation q p D s u δ
      let A := TableRing.monicFourthRoot p k D s t u δ
      let H := curveHistory q F P t A (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      ∃ Z x β : PTm n, (Γ ⊢[PRAAx] orbitSeed p k F P t Z D) ∧
        (Γ ⊢[PRAAx] squareIndex p d s t u β x) ∧
        ∀ (a : FamilyNetwork n) (b S : PTm n), (Γ ⊢[PRAAx] lt d (pw p a.r)) →
          let L := actionScalar q D R S
          let V := scalarVector q D (pred q) (L m)
          let data := squareResult a p b d S s u x C
          Γ ⊢[PRAAx] (squareNetwork a p).permutation ⋏
            networkProjection (squareNetwork a p) b D D d R S (L u) V data.1 data.2 := by
  intro p D F
  obtain ⟨m, hm, cor⟩ := septic_square_correction (Γ := Γ) hp residue
  refine ⟨m, hm, ?_⟩
  intro d s t hd k q u δ R P A H C
  have prime := num_prime (Γ := Γ) hp
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  obtain ⟨Z, orbit⟩ := septic_square_orbit hp residue k s t u hk
  obtain ⟨β, z₀, g, x, tests⟩ := cor d s t hd
  have twist := tests.andE₂.andE₂.andE₂.andE₁
  have rows := tests.andE₂.andE₂.andE₂.andE₂
  have div := internal_correction_index logProgram p F P t
    (MonicCoefficients.fourthParameter q p D s t u δ) d A (TableRing.quadraticWeight q F p β) z₀ g x
    prime hd hF ht rows.andE₁ rows.andE₂.andE₁ twist
  refine ⟨Z, x, β, orbit, .andI tests.andE₂.andE₂.andE₁.andE₁ (.andI rows.andE₁ div), ?_⟩
  intro a b S cut L V data
  let y := fourthReturn q p D S s u δ
  let r := residueRelation q p F P
  have unit := ModularArithmetic.prime_not_dvd_of_succ_power p two D prime Common.one_le_two
    ((inert_square p prime).eqTrans (Common.pw_two p).eqSymm)
  have norm := ModularArithmetic.frame_normalization p D D D one prime (.eqRefl _) unit
    (ValuationMul.not_dvd_one prime.andE₁)
  have routes := cyclotomic_routes { a with p := p, edges := positiveGaps two a.r }
    D D D prime (.eqRefl _) unit
  have packet := (inert_signed_action q p D S (primePowerInverse p k m) m prime.andE₁ hq
    (base_divides_power p k prime.andE₁ hk) hD (prime_power_inverse p k m prime hk hm)).andE₁
  have lin := fourth_linear_reduction q p D S s u δ hq hD
  refine .andI routes.andE₁ ?_
  have observed := observed_network quarticRetraction logProgram (squareNetwork a p) b d D D R S (L u) V
    F P t zero Z D (ReducedResidues.labels D) (frameInverse p D one) (D*(one*one)) y x C
    (coeffUnit p F r zero) rfl prime routes.andE₁ cut orbit.andE₁ routes.andE₂.andE₂
    routes.andE₂.andE₁ norm packet hF ht orbit.andE₂.andE₁ lin rows.andE₁ rows.andE₂.andE₂
  let z := squareNetwork a p
  have fit : Γ ⊢[PRAAx] le (volume z.Q b z.m) (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  have ext := fourth_split_linear q p D S s t u δ hq hD
  have tr := observed_linear_trace quarticEmbedding quarticRetraction logProgram
    q D R S F P t Z d (volume z.Q b z.m) z.Q D (ReducedResidues.labels D)
    (frameInverse p D one) (b*z.m) (D*(one*one)) (fourthData q p D s t u δ) y x
    hq hD fit orbit.andE₂.andE₁ ext.andE₁ ext.andE₂.andE₁ ext.andE₂.andE₂
  exact network_projection_congr z b D D d R S (L u) V data.1 _ data.2 tr observed

#print axioms septic_square_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
