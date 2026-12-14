import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalarTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedThetaMap
import IPRADerivations.Algebra.FiniteSeries.PrimitiveScalarLift

/-! # Three ramified tests from a point action and its theta identity

The order search supplies the generator at any prime. Use the
same signed speed for the point action and theta map, so its
square and its divisibility by Xᴵ follow from the packet.
Only the initial value and tail of the denominator and the two
curve identities remain as local input at an odd prime. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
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

theorem ramified_prime_tests (p d S a b f A m P Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let I := monus p one
      let D := I+I
      let u := pred q * (j*j)
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      let z := ramifiedAction q D I R S (L b)
      let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
      let ρ := generatorPower q D R S I
      let h := monicMul q D R S ρ A
      let N := succ (succ (succ m))
      (Γ ⊢[PRAAx] scalarCurveAction p (d+d) D I R S d a z b f ⋏
        entry P zero ≐ coeffUnit q D R S ⋏
        P ≐ jetAdd q D N (jetUnit q D R S N) (jetAct q D R S N ρ Q)) ∧
      ∀ packet : Γ ⊢[PRAAx] parameterPacket q p D (pred p) R S (L u) V,
        let c := packetTableContext q p D (pred p) R S (L u) V d (packet.wk (ψ := lt p d))
        curveThetaTest c a (coeffZero q D) z p m P (-(4 * constantTable c h))) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let z := ramifiedAction q D I R S (L b)
    let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
    let X := MonicBasis.basis q D one
    let h := monicMul q D R S (generatorPower q D R S I) A
    let w := primitiveSeed p
    Γ ⊢[PRAAx] neg (dvd p w) ⋏ parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S z z ≐ scalarVector q D (pred q) (L p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p (d+d) D R S d one (primeLift p (d+d) D R S w) (inverseWeight p w)
        (curveSeries p (d+d) D R S X d a h) ⋏
      ramifiedLogResult p d D I R S V a h A := by
  intro q j I D u R L z V X h w
  obtain ⟨rows,test⟩ := data
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have idx := Common.pos_of_two_le hp.andE₁
  have period : Γ ⊢[PRAAx] I ≐ pred p :=
    (monus_succ p zero).eqTrans (congrPred (monus_zero p))
  have width : Γ ⊢[PRAAx] le two I := Common.le_of_lt_succ
    (le_congr (.eqRefl _) (idx.eqTrans (congrSucc period.eqSymm))
      (PhiLower.three_le_of_odd_prime hp odd))
  have hD := le_trans Common.one_le_two (le_trans width (le_add_right I I))
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  have seed := primitive_scalar_lift p (d+d) D R S hp hk hD hR
  have first := ramified_scalar_equation p d S a b f w hp hd hb width seed.andE₁
    (.andI seed.andE₂ rows.andE₁)
  have packet : Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V := first.andE₁
  have dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a := first.andE₂.andE₂
  ipra_rw [period] at packet using [subst_parameterPacket]
  ipra_rw [period] at dil using [subst_curveDilation]
  refine .andI seed.andE₁ (ramified_scalar_tests p d S a b f w h A hp hd hb odd seed.andE₁
    (.andI seed.andE₂ (.andI rows.andE₁ (.andI (.eqRefl _) ?_))))
  refine ramified_curve_read_of_theta p d D R S (L u) V a h A z
    (scalarVector q D (pred q) (L b)) m P Q hp packet dil first.andE₂.andE₁
    ?_ ?_ rows.andE₂.andE₁ ?_ (test packet)
  · ipra_rw [period.eqSymm] using [subst_coeffMul,subst_generatorPower]
  · ipra_rw [period.eqSymm] using [subst_coeffMul,subst_generatorPower]
  · ipra_rw [period.eqSymm] using [subst_jetAdd,subst_jetAct,subst_generatorPower]
    exact rows.andE₂.andE₂

#print axioms ramified_prime_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
