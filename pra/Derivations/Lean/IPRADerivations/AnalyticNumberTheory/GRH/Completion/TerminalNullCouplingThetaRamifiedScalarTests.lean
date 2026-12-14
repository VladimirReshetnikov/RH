import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSeedLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalarTwist

/-! # Three ramified tests from the scalar curve equation

One scalar supplies both the orbit coordinate and the twist. The
slope calculation uses the prescribed correction and a comparison
of the first horizontal derivative selected by the period. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_scalar_tests (p d S a b f w h A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let I := monus p one
      let D := I+I
      let u := pred q * (j*j)
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      let P := ramifiedAction q D I R S (L b)
      let Z := primeLift p (d+d) D R S w
      Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S Z (pred (pw p one)) ⋏
        scalarCurveAction p (d+d) D I R S d a P b f ⋏
        h ≐ monicMul q D R S (generatorPower q D R S I) A ⋏ ramifiedCurveRead p d D R S a A) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let P := ramifiedAction q D I R S (L b)
    let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S P P ≐ scalarVector q D (pred q) (L p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p (d+d) D R S d one (primeLift p (d+d) D R S w) (inverseWeight p w)
        (curveSeries p (d+d) D R S X d a h) ⋏
      ramifiedLogResult p d D I R S V a h A := by
  intro q j I D u R L P V X
  have h₃ := PhiLower.three_le_of_odd_prime hp odd
  have idx := Common.pos_of_two_le hp.andE₁
  have period : Γ ⊢[PRAAx] I ≐ pred p := by
    ipra_lc natEq idx - natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))
  have width : Γ ⊢[PRAAx] le two I :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) (idx.eqTrans (congrSucc period.eqSymm)) h₃)
  have both := ramified_scalar_twist p d S a b f w h hp hd hb width hw (.andI data.andE₁ data.andE₂.andE₁)
  have dim : Γ ⊢[PRAAx] D ≐ I*two := by unfold D; ipra_ring
  have third := ramified_seed_log p d D I R S (L u) V a w h A hp odd hd both.andE₁ period dim
    both.andE₂.andE₂.andE₁ hw data.andE₁ data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂
  exact .andI both.andE₁ (.andI both.andE₂.andE₁ (.andI both.andE₂.andE₂.andE₁
    (.andI both.andE₂.andE₂.andE₂ third)))

#print axioms ramified_scalar_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
