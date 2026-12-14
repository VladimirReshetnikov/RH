import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCalibration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ProgressionGap
import IPRADerivations.DiophantineNumberTheory.WilsonConverse

/-! # The ramified prime tangent before projection

The p-th derivative of Y survives the degree-one filter. Multiply
the shifted dilation by p! to remove the clearing weight. After
cancelling the common power, Wilson's theorem fixes the sign of the
quotient and the packet kernel supplies the residual factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonConverse (wilson_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_prime_tangent_row (p d D R S V a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] le p d)
    (hD : Γ ⊢[PRAAx] le one D)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a) :
    let q := pw p (d+d)
    let I := pred p
    let H := curveHistory q D R S a (coeffZero q D) d
    let Y := dividedCurveParameter p d D I R S a
    Γ ⊢[PRAAx] scalarVector q D (pw p p)
      (monicMul q D R S (generatorPower q D R S I) (inst2 readY p H)) ≐
        scalarVector q D (pw p (succ p)) (scalarVector q D (fact I) (entry Y p)) := by
  let k := d+d
  let q := pw p k
  let I := pred p
  let H := curveHistory q D R S a (coeffZero q D) d
  let T := curveParameter p k D I R S d a
  let Y := dividedCurveParameter p d D I R S a
  let ρ := generatorPower q D R S I
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := pw_one_le pos k
  have ep := Common.pos_of_one_le pos
  have hI := Common.le_of_lt_succ (le_congr (.eqRefl two) ep hp.andE₁)
  have same := (congrAp2 remF ep (.eqRefl I)).eqTrans (ModularArithmetic.succ_same_class I hI)
  have hi := Common.lt_succ_of_le live
  have idx : Γ ⊢[PRAAx] monus p one ≐ I := by
    refine succ_inj (Prf.eqTrans ?_ ((eq_add_of_le pos).eqSymm.eqTrans ep))
    ipra_ring
  have first : Γ ⊢[PRAAx] entry T p ≐ scalarVector q D (weight p k (p+p) p) (inst2 readY p H) :=
    (congruence_part_keep _ _ _ _ _ _ _ hi same).eqTrans
      ((sequence_decode readY hi).eqTrans (readY_row (derivative_row_at _ _ _ _ _ _ live)))
  have row : Γ ⊢[PRAAx] scalarVector q D (weight p k (p+p) p)
      (monicMul q D R S ρ (inst2 readY p H)) ≐ scalarVector q D (pw p p) (entry Y p) := by
    refine (monic_scalar_right _ _ _ _ _ _ _ hq hD).eqSymm.eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) idx.eqSymm)
      first.eqSymm).eqTrans ?_
    exact (shift_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans
      ((entry_congr dil.andE₁ (.eqRefl _)).eqTrans (jet_dilation_at _ _ _ _ _ _ hi))
  have fac : Γ ⊢[PRAAx] fact p ≐ fact I * p :=
    (congrAp2 factF ep (.eqRefl _)).eqTrans ((fact_succ I zero).eqTrans (congrMul (.eqRefl _) ep.eqSymm))
  have scaled := scalar_right_congr q D (fact p) row
  refine Prf.eqTrans ?_ (scaled.eqTrans ?_)
  · refine Prf.eqTrans ?_ (scalar_vector_multiply _ _ _ _ _ hq).eqSymm
    exact scalar_residue_congr _ _ _ _ _ hq ((weight_factorial p k p hp).eqSymm.eqTrans
      (congrAp2 remF (mul_comm _ _) (.eqRefl _)))
  · refine (scalar_vector_multiply _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_
      (scalar_vector_multiply _ _ _ _ _ hq).eqSymm)
    have e : Γ ⊢[PRAAx] fact p * pw p p ≐ pw p (succ p) * fact I := by
      ipra_rw [fac,pw_succ]
      ipra_ring
    ipra_rw [e] using [subst_scalarVector]

theorem ramified_prime_tangent (p d D R S U V a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] le p d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a) :
    let q := pw p (d+d)
    let I := pred p
    let H := curveHistory q D R S a (coeffZero q D) d
    let ρ := generatorPower q D R S I
    let A := monicMul q D R S ρ (inst2 readY p H)
    let B := scalarVector q D (pred q) (unit (monicPacket q D R S))
    let Z := parameterQuotient q p D I R S V (quotientVector p D A) B
    Γ ⊢[PRAAx] A ≐ scalarVector q D p (sumVector q D B (monicMul q D R S ρ Z)) := by
  intro q I H ρ A B Z
  let Y := dividedCurveParameter p d D I R S a
  have pack := packet
  unfold parameterPacket at pack
  ipra_rcases pack as ⟨h₂,hq,div,hi,hI,hD,hR,_,root,inv⟩
  have pos := le_trans Common.one_le_two h₂
  have big := le_trans Common.one_le_two hq
  have room : Γ ⊢[PRAAx] lt (succ p) (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add live (le_trans h₂ live))
  have row := ramified_prime_tangent_row p d D R S V a hp live (le_trans Common.one_le_two hD) dil
  have split := packet_power_quotient p (d+d) D I p _ _ hp room hI div row
  have ep := Common.pos_of_one_le pos
  have red := parameter_first_projection q p D I R S U V d (succ I) Y _
    packet (le_congr (.eqRefl _) ep h₂)
    (le_congr ep (.eqRefl _) live) dil.andE₂
  have hit := (scalar_right_congr p I one (entry_congr (.eqRefl Y) ep)).eqTrans red
  have wilson : Γ ⊢[PRAAx] rem (fact I) p ≐ rem (pred q) p := by
    have pred := (Division.div_mod_of_lt ep (Common.pred_lt ep)).andE₂
    exact (wilson_prime hp).eqTrans (pred.eqSymm.eqTrans (rem_pred_multiple p q pos big div).eqSymm)
  have same : Γ ⊢[PRAAx] scalarVector p I one (quotientVector p D A) ≐ scalarVector p I one B := by
    refine split.andE₂.eqTrans ((project_scale _ _ _ _ _ _ pos big div hI).eqTrans ?_)
    refine (scalar_right_congr _ _ _ hit).eqTrans ((scalar_residue_congr _ _ _ _ _ pos wilson).eqTrans ?_)
    exact (scalar_right_congr _ _ _ (project_unit _ _ _ _ _ _ zero h₂ hq hi hI hR).eqSymm).eqTrans
      (project_scale _ _ _ _ _ _ pos big div hI).eqSymm
  have lift := kernel_lift _ _ _ _ _ _ _ _ _ _ hq pos div hD hI hR root inv same
  refine (one_product _ _ _ _ _ _ big).eqSymm.eqTrans ((split.andE₁.eqSymm).eqTrans ?_)
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ lift)
  refine Prf.eqTrans ?_ (scalar_vector_multiply _ _ _ _ _ big).eqSymm
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]

#print axioms ramified_prime_tangent_row
#print axioms ramified_prime_tangent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
