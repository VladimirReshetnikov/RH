import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSepticAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSepticRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalarTests

/-! # Three ramified tests at seven with computed curve data

Only a primitive scalar seed is required in addition to the
positive truncation. The speed, curve coefficient, Gaussian
correction and the four polynomial tables are all computed in
the original ramified packet. -/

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
open RationalMap
open LeanProofs.IPRA.PTm (num)
open BertrandCertificate (prime_7)
open ModularArithmetic (primePowerInverse odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_septic_tests (d S w : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] neg (dvd (num 7) w))
    (gen :
      let p : PTm n := num 7
      let k := d+d
      let q := pw p k
      let j := primePowerInverse p k one
      let I := monus p one
      let D := I+I
      let u := pred q * (j*j)
      let R := weightedRoot q p u
      Γ ⊢[PRAAx] primitiveResidue p k D R S (primeLift p k D R S w) (pred (pw p one))) :
    let p : PTm n := num 7
    let k := d+d
    let q := pw p k
    let j := primePowerInverse p k one
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let z := ramifiedAction q D I R S (L one)
    let V := scalarVector q D (pred q) (monicMul q D R S (L one) (L one))
    let X := MonicBasis.basis q D one
    let ρ := generatorPower q D R S I
    let a := ramifiedSepticCoefficient k D R S ρ
    let H := septicWeight q D R S ρ
    let h := coeffMul q D R S ρ H
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S z z ≐ scalarVector q D (pred q) (L p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p k D R S d one (primeLift p k D R S w) (inverseWeight p w)
        (curveSeries p k D R S X d a h) ⋏
      ramifiedLogResult p d D I R S V a h H := by
  intro p k q j I D u R L z V X ρ a H h
  let W := halfComplement q D R S ρ
  let f := descendedAction q D R S d a W
  have hp : Γ ⊢[PRAAx] prime p := prime_7
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := (div_mod_unique (z := succ (succ (succ (succ (succ two))))) (q := succ two)
      (r := one) (K' := one) (by ipra_ring) (le_refl two)).andE₂
  have idx := Common.pos_of_two_le hp.andE₁
  have period : Γ ⊢[PRAAx] I ≐ pred p := by
    ipra_lc natEq idx - natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))
  have index := (congrSucc period).eqTrans idx.eqSymm
  have width : Γ ⊢[PRAAx] le two I := Common.le_of_lt_succ
    (le_congr (.eqRefl _) index.eqSymm (PhiLower.three_le_of_odd_prime hp odd))
  have dim : Γ ⊢[PRAAx] D ≐ I*two := by unfold D; ipra_ring
  have pack := ramified_unit_packet p k I S hp (le_trans hd (le_add_right d d)) width
  have act := ramified_septic_action k D I R S (L u) V d hd pack.andE₁ index dim pack.andE₂
  have rem1 := (Division.div_mod_of_lt idx hp.andE₁).andE₂
  have hb : Γ ⊢[PRAAx] neg (rem one p ≐ zero) :=
    .impI ((Common.ne_of_lt (le_refl one)).impE (Prf.eqSymm (rem1.wk.eqSymm.eqTrans Prf.hyp0)))
  have data := ramified_scalar_equation p d S a one f w hp hd hb width hw (.andI gen act)
  have read := ramified_septic_read d D I R S (L u) V pack.andE₁ dim period pack.andE₂ data.andE₂.andE₂
  exact ramified_scalar_tests p d S a one f w h H hp hd hb odd hw
    (.andI gen (.andI act (.andI (.eqRefl _) read)))

#print axioms ramified_septic_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
