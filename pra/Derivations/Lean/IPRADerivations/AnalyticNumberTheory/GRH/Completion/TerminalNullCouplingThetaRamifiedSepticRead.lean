import IPRADerivations.Algebra.DividedPowers.DescendedSepticData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCurveRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSepticCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSeedLog
import IPRADerivations.Algebra.DividedPowers.DescendedSepticExplicit

/-! # The ramified derivative test at seven with computed inputs

Choose the square-root lift reducing to two. Build the scalar and
the Gaussian coefficient by two halvings and use the explicit
arrays of the marked degree-seven map. The only remaining curve
hypothesis for the horizontal read is the dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_septic_read (d D I R S U V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw (num 7) (d+d)) (num 7) D I R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ I*two)
    (period : Γ ⊢[PRAAx] I ≐ pred (num 7))
    (sign : let q := pw (num 7) (d+d)
      Γ ⊢[PRAAx] U ≐ scalarVector q D (pred q) (unit (monicPacket q D R S)))
    (dil : let q := pw (num 7) (d+d)
      let a := ramifiedSepticCoefficient (d+d) D R S (generatorPower q D R S I)
      Γ ⊢[PRAAx] curveDilation (num 7) d D I R S V a) :
    let q := pw (num 7) (d+d)
    let ρ := generatorPower q D R S I
    let a := ramifiedSepticCoefficient (d+d) D R S ρ
    Γ ⊢[PRAAx] ramifiedCurveRead (num 7) d D R S a (septicWeight q D R S ρ) := by
  ipra_rw [period] at packet using [subst_parameterPacket]
  ipra_rw [period] at dim
  ipra_rw [period] at dil using [subst_curveDilation,subst_ramifiedSepticCoefficient,subst_generatorPower]
  ipra_rw [period] using [subst_ramifiedCurveRead,subst_ramifiedSepticCoefficient,
    subst_generatorPower,subst_septicWeight]
  let p : PTm n := num 7
  let q := pw p (d+d)
  let ρ := generatorPower q D R S (pred p)
  let a := ramifiedSepticCoefficient (d+d) D R S ρ
  let W := halfComplement q D R S ρ
  let H := septicWeight q D R S ρ
  let h := coeffMul q D R S ρ H
  let α := coeffScale q D (pred q) ρ
  let pp := packet.wk (ψ := lt p d)
  let c := packetTableContext q p D (pred p) R S U V d pp
  have sq := ramified_septic_square _ _ _ _ _ _ _ d pp dim.wk sign.wk
  have curve := (ramified_septic_coefficient _ _ _ _ _ _ _ d pp dim.wk sign.wk).1
  have odd : (lt p d :: Γ) ⊢[PRAAx] rem q two ≐ one :=
    ModularArithmetic.odd_power _ _ (div_mod_unique (z := succ (succ (succ (succ (succ two))))) (q := succ two)
      (r := one) (K' := one) (by ipra_ring) (le_refl two)).andE₂
  refine ramified_curve_read p d D R S U V a H α one (descendedTableP q D R S W)
    (ramifiedThetaConstant q D h) prime_7 packet dil ?_
  exact ramified_descended_data c ρ a α (descendedTableA q D R S W)
    (descendedTableB q D R S W) (descendedTableC q D R S W) (descendedTableP q D R S W)
    odd sq (of_table_const_neg c ρ) curve (descended_table_a_initial _ _ _ _ _)
    (descended_table_b_initial _ _ _ _ _) (descended_table_p_initial _ _ _ _ _)
    ⟨descended_table_a c W,descended_table_b c W,descended_table_c c W,descended_table_p c W⟩

#print axioms ramified_septic_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
