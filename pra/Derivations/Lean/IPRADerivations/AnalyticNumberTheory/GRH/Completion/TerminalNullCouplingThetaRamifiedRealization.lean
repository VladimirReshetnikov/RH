import IPRADerivations.Algebra.DividedPowers.RamifiedActionExistence
import IPRADerivations.Algebra.DividedPowers.RamifiedThetaExistence
import IPRADerivations.Algebra.DividedPowers.CurveThetaContext
import IPRADerivations.Algebra.FiniteSeries.GeneratorProjection
import IPRADerivations.Algebra.FiniteSeries.ProjectedKernel
import IPRADerivations.Foundations.NumeralParity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedPrimeTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow

/-! # Ramified prime tests from an integral realization

Choose the residue multiplier before defining the weighted relation.
Projection kills the signed speed, and the same realization supplies
the motion, the normalized denominator and the theta correction. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open ModularArithmetic (primePowerInverse primitiveSeed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_odd)
open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

theorem ramified_realization {L : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    {p₀ r : ℕ} {v y : L} {V₀ P₀ : Polynomial L}
    (π : L →+* ZMod p₀) (kernel : ∀ x, π x = 0 → y ∣ x)
    (first : OddCoordinate v y V₀ P₀ r) (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀)
    (twoUnit : IsUnit (2 : L)) (nz : y ≠ 0) (ramified : π y = 0)
    (good : IsUnit ((π v)^4 - 64)) :
    let p := (num p₀ : PTm n)
    let hp := num_prime (Γ := Γ) prime₀
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ (d S a : PTm n) (hd : Γ ⊢[PRAAx] le one d),
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let F := actionScalar q D R S
    let z := ramifiedAction q D I R S (F b)
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let hD := le_trans (Common.one_le_monus_of_lt one p hp.andE₁) (le_add_right I I)
    let hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
    let ctx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    ∀ φ : L →+* Carrier ctx, φ v = constantTable ctx a → φ y = constantTable ctx z →
    ∃ A : PTm n,
    let V := scalarVector q D (pred q) (monicMul q D R S (F b) (F b))
    let X := MonicBasis.basis q D one
    let h := monicMul q D R S (generatorPower q D R S I) A
    let w := primitiveSeed p
    Γ ⊢[PRAAx] neg (dvd p w) ⋏ parameterPacket q p D I R S (F u) V ⋏
      monicMul q D R S z z ≐ scalarVector q D (pred q) (F p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p (d+d) D R S d one (primeLift p (d+d) D R S w) (inverseWeight p w)
        (curveSeries p (d+d) D R S X d a h) ⋏
      ramifiedLogResult p d D I R S V a h A := by
  intro p hp
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := num_odd ⟨r, degree.symm⟩
  obtain ⟨b, hb, action⟩ := Cleared.exists_ramified_action π kernel first prime₀ degree
    twoUnit nz ramified good p hp (.eqRefl _) odd
  refine ⟨b, hb, ?_⟩
  intro d S a hd q j I D u R F z hq hD hR ctx φ base speed
  have hk := le_trans hd (le_add_right d d)
  have div := ModularArithmetic.base_divides_power _ _ hp.andE₁ hk
  have hi : Γ ⊢[PRAAx] le one I := Common.one_le_monus_of_lt one p hp.andE₁
  have size : Γ ⊢[PRAAx] succ I ≐ p := by
    have period : Γ ⊢[PRAAx] I ≐ pred p :=
      (monus_succ p zero).eqTrans (congrPred (monus_zero p))
    exact (congrSucc period).eqTrans (Common.pos_of_two_le hp.andE₁).eqSymm
  have width : Γ ⊢[PRAAx] le two I := Common.le_of_lt_succ
    (le_congr (.eqRefl _) size.eqSymm (PhiLower.three_le_of_odd_prime hp odd))
  have signed := ramified_signed_action q p I S j b hp.andE₁ hq div width
    (ModularArithmetic.prime_power_inverse p (d+d) b hp hk hb)
  have hom := packet_hom _ _ _ _ _ _ _ _ signed.andE₁.andE₁
  have dim := le_trans width (le_add_right I I)
  have kill := MonicCoefficients.project_generator_power p q D I R S (F u) hp.andE₁ hq div
    (le_add_right I I) dim hR (weighted_root_power q p D S u hq dim)
  let ρ := generatorPower q D R S I
  let B := scalarVector q D (pred q) (F b)
  have killed := map_kernel_product projectBody q D R S p I zero zero (pairT p I) ρ B hom kill
  obtain ⟨f, motion⟩ := action (d+d) D I R S d a z hq hD hR hd hi size killed hom φ base speed
  have factor : constantTable ctx ρ ∣ φ y :=
    ⟨constantTable ctx B, speed.trans (constant_table_mul ctx ρ B)⟩
  obtain ⟨A, m, T, Q, ht, tail, test⟩ := exists_ramified_theta π kernel first prime₀ degree
    twoUnit nz ramified ctx hd a z ρ φ base speed factor
  refine ⟨A, ramified_prime_tests p d S a b f A m T Q hp hd hb odd
    ⟨.andI motion (.andI ht tail), ?_⟩⟩
  intro packet
  have ext := test.change_context (Δ := lt p d :: Γ) (fun h => h.wk)
  rw [map_neg, map_mul, map_ofNat, contextHom_constant] at ext
  exact ext

#print axioms ramified_realization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
