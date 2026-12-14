import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDifferentials
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.FiniteSeries.VelocityShift
import IPRADerivations.Algebra.FiniteSeries.ParameterFirstPower

/-! # The first ramified coefficient of the divided curve parameter

Projecting Y = z + Yᵖ + Xᴵ W identifies Yₚ in the small packet.
The velocity equation, inversion and dilation give the corresponding
cleared identity in the original packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_first_projection (q p D I R S U V d m Y W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hm : Γ ⊢[PRAAx] le two m) (live : Γ ⊢[PRAAx] le m d)
    (eq : Γ ⊢[PRAAx] parameterEquation q D I R S d Y W m) :
    Γ ⊢[PRAAx] scalarVector p I one (entry Y m) ≐ unit (monicPacket p I zero zero) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,hi,hI,hD,hR,zeroR,root,_⟩
  have hom := projection_hom p q D I R S zero hp hq div hi hI hR zeroR
  have low := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom eq.andE₁
  have z := pw_one_le (le_trans Common.one_le_two hp) I
  have atM := Common.lt_succ_of_le live
  have proj := project_parameter _ _ _ _ _ _ zero _ _ _ _ _ hp hq div hi hI hD hR zeroR root eq.andE₂
  exact (project_jet_at _ _ _ _ _ atM).eqSymm.eqTrans
    (parameter_first_power _ _ _ _ _ _ _ hp hi z hm atM low proj).andE₂

theorem ramified_velocity_row (p d D R S U V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] le p d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (pred p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let I := pred p
    let W := projectedOmega q D I R S d a E
    let Y := dividedCurveParameter p d D I R S a
    Γ ⊢[PRAAx] scalarVector q D (pw p p) (monicMul q D R S (generatorPower q D R S I) (entry W I)) ≐
      scalarVector q D (pw p (succ p)) (scalarVector q D (pred q) (entry Y p)) := by
  let k := d+d
  let q := pw p k
  let I := pred p
  let T := curveParameter p k D I R S d a
  let B := projectedVelocity q D I R S d a E
  let W := projectedOmega q D I R S d a E
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hp.andE₁
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have hi : Γ ⊢[PRAAx] lt I d := le_congr (Common.pos_of_one_le pos) (.eqRefl _) live
  have hd := le_trans pos live
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have step := projected_velocity_step p k D I R S d a E I hp hq hD hR hd hI he change hi
  have lead := velocity_leading q D R S p d I T B hq hD hR hI (le_of_lt hi) init.andE₁ init.andE₂
    (congruence_part_support _ _ _ _ _ _) step
  have inv := class_zero_inverse q D R S (succ d) I B W (le_trans Common.one_le_two hq) hD hI
    (Common.lt_succ_of_le (le_of_lt hi)) (congruence_part_support _ _ _ _ _ _)
    (projected_velocity_initial q D I R S d a E hq hD hR hd he)
    (projected_omega_initial q D I R S d a E hq hD hR hd he)
    (projected_omega_mul q D I R S d a E hq hD hR hd he)
    (fun A => monic_unit_action q D R S A hq hD hR)
  exact velocity_shift_leading q D R S p d T B W _ _ hq hD pos live lead inv
    (monic_unit_action q D R S _ hq hD hR) dil.andE₁

#print axioms parameter_first_projection
#print axioms ramified_velocity_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
