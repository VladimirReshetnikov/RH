import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSignedAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrimeCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketCancelTable

/-! # The ramified packet at scalar one

The canonical prime-power inverse of one represents one. Keep the
weighted presentation of the root used by the curve action and
recover the signed unit needed by the quadratic lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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
open ModularArithmetic (base_divides_power primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_unit_packet (p k I S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (width : Γ ⊢[PRAAx] le two I) :
    let q := pw p k
    let j := primePowerInverse p k one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (monicMul q D R S (L one) (L one))
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      L u ≐ scalarVector q D (pred q) (unit (monicPacket q D R S)) := by
  intro q j D u R L V
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := Common.pos_of_two_le hq
  have div := base_divides_power _ _ hp.andE₁ hk
  have rem1 := (Division.div_mod_of_lt (Common.pos_of_two_le hp.andE₁) hp.andE₁).andE₂
  have hb : Γ ⊢[PRAAx] neg (rem one p ≐ zero) :=
    .impI ((Common.ne_of_lt (le_refl one)).impE (Prf.eqSymm (rem1.wk.eqSymm.eqTrans Prf.hyp0)))
  have inv := prime_power_inverse p k one hp hk hb
  have signed := ramified_signed_action q p I S j one hp.andE₁ hq div width inv
  refine .andI signed.andE₁.andE₁ ?_
  have same : Γ ⊢[PRAAx] rem j q ≐ rem one q :=
    (congrAp2 remF (Common.mul_one_right j).eqSymm (.eqRefl _)).eqTrans
      (inv.eqTrans (Division.div_mod_of_lt pos hq).andE₂.eqSymm)
  refine scalar_residue_congr _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  refine (rem_mul_congr pos (.eqRefl (rem (pred q) q)) (rem_mul_congr pos same same)).eqTrans ?_
  ipra_rw [Common.mul_one_right,Common.mul_one_right]

theorem ramified_unit_speed (c : TableContext Γ) (I : PTm n) :
    constantTable c (ramifiedAction c.q c.F I c.R c.S (actionScalar c.q c.F c.R c.S one)) =
      -constantTable c (generatorPower c.q c.F c.R c.S I) := by
  refine (constant_table_mul c _ _).trans ?_
  have neg : constantTable c (coeffScale c.q c.F (pred c.q) (actionScalar c.q c.F c.R c.S one)) = -1 :=
    (of_table_const_neg c _).trans (congrArg Neg.neg (of_table_const_scale_one c (coeffUnit c.q c.F c.R c.S)))
  exact (congrArg (_ * ·) neg).trans (_root_.mul_neg_one _)

#print axioms ramified_unit_packet
#print axioms ramified_unit_speed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
