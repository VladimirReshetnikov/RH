import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketCancelTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedDigits
import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.Primes.Bertrand.BertrandCertificate

/-! # A ramified septic coefficient lifting the residue two

For ρ² = −7 the equation 2a² = 15 − 3ρ is 2a² = 8 − ρ(3 + ρ).
The generic quadratic iteration terminates after twice the precision.
The computed lift differs from 2 by an explicit multiple of ρ. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num)
open ModularArithmetic (primePowerInverse subst_primePowerInverse prime_power_inverse)
open BertrandCertificate (prime_7)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedSepticCoefficient (k D R S ρ : PTm n) :=
  let q := pw (num 7) k
  let z := coeffAdd q D (coeffScale q D (num 3) (coeffUnit q D R S)) ρ
  squareLift q D R S ρ z (primePowerInverse (num 7) k (num 32)) (k*two)
ipra_subst ramifiedSepticCoefficient [subst_squareLift,subst_primePowerInverse,pw,
  subst_coeffScale,subst_coeffUnit,subst_coeffAdd]

theorem project_square_lift (p q D I R S U V z j i : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    let ρ := generatorPower q D R S I
    let a := squareLift q D R S ρ z j i
    Γ ⊢[PRAAx] scalarVector p I one a ≐ scalarVector p I two (unit (monicPacket p I zero zero)) := by
  intro ρ a
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,hi,hI,hD,hR,low,root,_⟩
  let x := scalarVector q D two (unit (monicPacket q D R S))
  refine (project_difference p q D I R S U a x (squareLiftCorrection q D R S ρ z j i)
    hp hq div hi hI hD hR low root (.eqRefl _)).eqTrans ?_
  refine (project_scale _ _ _ _ _ _ (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq) div hI).eqTrans ?_
  exact scalar_right_congr _ _ _ (project_unit _ _ _ _ _ _ _ hp hq hi hI hR)

theorem ramified_packet_sign (q D R S : PTm n) :
    Γ ⊢[PRAAx] scalarVector q D (monus q one) (unit (monicPacket q D R S)) ≐
      scalarVector q D (pred q) (unit (monicPacket q D R S)) := by
  have e : Γ ⊢[PRAAx] monus q one ≐ pred q :=
    (monus_succ q zero).eqTrans (congrPred (monus_zero q))
  ipra_rw [e] using [subst_scalarVector]

theorem ramified_septic_square (k D I R S U V d : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw (num 7) k) (num 7) D I R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ I * two)
    (sign : let q := pw (num 7) k
      Γ ⊢[PRAAx] U ≐ scalarVector q D (pred q) (unit (monicPacket q D R S))) :
    let q := pw (num 7) k
    let c := packetTableContext q (num 7) D I R S U V d packet
    let ρ := generatorPower q D R S I
    constantTable c ρ ^ 2 = -7 := by
  intro q c ρ
  have negative : constantTable c U = -1 :=
    (constant_table_congr c sign).trans (of_table_const_neg c (coeffUnit q D R S))
  have root := packet_quadratic_generator _ _ _ _ _ _ _ _ packet dim
  refine (constant_table_power_two c ρ).symm.trans ((constant_table_congr c root).trans ?_)
  refine (constant_table_scale c (num 7) U).trans ?_
  rw [negative,table_scalar_num]
  norm_num

theorem ramified_septic_coefficient (k D I R S U V d : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw (num 7) k) (num 7) D I R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ I * two)
    (sign : let q := pw (num 7) k
      Γ ⊢[PRAAx] U ≐ scalarVector q D (pred q) (unit (monicPacket q D R S))) :
    let q := pw (num 7) k
    let c := packetTableContext q (num 7) D I R S U V d packet
    let ρ := generatorPower q D R S I
    let a := ramifiedSepticCoefficient k D R S ρ
    2 * constantTable c a ^ 2 = 15 - 3 * constantTable c ρ ∧
      (Γ ⊢[PRAAx] scalarVector (num 7) I one a ≐
        scalarVector (num 7) I two (unit (monicPacket (num 7) I zero zero))) := by
  intro q c ρ a
  refine ⟨?_, project_square_lift _ _ _ _ _ _ _ _ _ _ _ packet⟩
  have hk : Γ ⊢[PRAAx] le one k := by
    have hq := packet.andE₂.andE₁
    ipra_cases (zero_or_succ k) as [z,pos] with [hq]
    · ipra_rw [z,pw_zero] at hq using [pw]
      exact le_lt_absurd _ hq (le_refl two)
    · exact Common.one_le_of_pos pos
  have inv := prime_power_inverse (num 7) k (num 32) prime_7 hk
    (.impI (not_dvd_num 32 7 (by decide) (by decide) (.eqRefl _) .hyp0))
  have sq := ramified_septic_square k D I R S U V d packet dim sign
  have root := packet_quadratic_generator _ _ _ _ _ _ _ _ packet dim
  have nil := root_power_nilpotent c ρ (num 7) U k root
    (dvd_self' (Common.pos_of_one_le (table_modulus_pos c)))
  let z := coeffAdd c.q c.F (coeffScale c.q c.F (num 3) (coeffUnit c.q c.F c.R c.S)) ρ
  refine (constant_square_lift c ρ z _ _ inv nil).trans ?_
  unfold z
  rw [constant_table_add,constant_table_scale,table_scalar_num,constant_table_one]
  norm_num
  linear_combination -sq

#print axioms subst_ramifiedSepticCoefficient
#print axioms project_square_lift
#print axioms ramified_packet_sign
#print axioms ramified_septic_square
#print axioms ramified_septic_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
