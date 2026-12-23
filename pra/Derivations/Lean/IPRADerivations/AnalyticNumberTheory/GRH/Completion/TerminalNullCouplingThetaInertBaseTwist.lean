import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSymmetryTwist
import IPRADerivations.Algebra.DividedPowers.HorizontalThetaTest
import IPRADerivations.Algebra.FiniteSeries.IntegralTwistMap

/-! # A denominator in the base parameter ring for the inert twist

The speed enters the denominator test only through its square −δ.
Map the denominator to the translated extension after testing it.
Its constant and linear coefficients then need no further comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd weighted_root_lt)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing
open Cleared (translatedCurveTwist)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)
open MonicCoefficients (translatedRelation translationEmbeddingData translation_split_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_twist_of_base (p d S a b δ t g m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D t u δ
    let α := monicRoot p k D t u δ
    let Y := translatedCoordinate p k J r t d (inst2 packedEvalBody a x)
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let dim := ExponentialScales.inert_degree p hp.andE₁
    let hD := le_trans Common.one_le_two dim
    let hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
    let ctx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    (Γ ⊢[PRAAx] jetRescale q J r t (succ d) α Y ≐ evalJet q J r t d (succ d) Y g) →
    (Γ ⊢[PRAAx] le (p*p) d ⟶ primeSquareResidue p k D (inertDerivative p k D R S a)
      (actionScalar q D R S b)) →
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q D R S) →
    horizontalThetaTest ctx a (coeffScalar q D R S (pred q * δ)) δ m P e →
    let β := coeffScale q D (primePowerInverse p k δ) (entry P one)
    let h := quadraticWeight q D p β
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      translatedCurveTwist p k D S u δ t d a h ⋏
      inertLogResult p d R S V a h (inertSymmetryCoefficient p d S a u δ t g) := by
  intro k q D u R J r x α Y hq dim hD hR ctx sym deriv hP test
  let : UnitalCoefficients := ⟨MonicCoefficients.monic_unit_action⟩
  let f := packedEvalBody
  let B := coeffScalar q D R S (pred q * δ)
  let M := succ (succ (succ m))
  let Q := jetMap f M x P
  have split := (translation_split_linear q p D S u δ t hq dim).andE₁
  have hom := split.andE₂.andE₂.andE₁
  have hJ := split.andE₁
  have hr := split.andE₂.andE₁
  let dst : TableContext Γ := ⟨q,J,r,t,d,hq,hJ,hr⟩
  have root := monic_root p k D t u δ hp (le_trans hd (le_add_right d d)) hD odd
    (noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss)
  have sq : constantTable dst (inst2 f B x) = constantTable dst α ^ 2 := by
    have eq := coeff_map_scalar f q D R S q J r t x (pred q * δ) hq hD hR hq hJ hr hom
    rw [_root_.pow_two, ← constant_table_mul]
    exact constant_table_congr dst (eq.eqTrans (root.andE₂.eqTrans
      (scale_mul q J (pred q) δ (coeffUnit q J r t) (le_trans Common.one_le_two hq))).eqSymm)
  have moved := horizontal_theta_map f q D R S J r t x d a B α δ m P e hq hD hR hJ hr hom sq test
  refine inert_twist_of_symmetry p d S a b δ t g m Q (entry P one) (inst2 f e x)
    hp hd odd hb miss sym deriv ?_ ?_ moved
  · exact jet_map_initial_unit f _ _ _ _ _ _ _ _ _ _ _ hom (Common.one_le_succ _) hP
  · exact constant_table_congr dst (jet_map_at f M x P one (Common.succ_le_succ (Common.one_le_succ _)))

#print axioms inert_twist_of_base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
