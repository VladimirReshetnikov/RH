import IPRADerivations.Algebra.DividedPowers.DescendedSepticProjection
import IPRADerivations.Algebra.DividedPowers.DescendedSepticTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketCancelTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSignedAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSymmetry

/-! # The ramified scalar action on the descended degree-seven chart

Both the characteristic-zero polynomial identities and the full
residue action use the same three explicit coefficient arrays.
The projection kills the speed because it contains the I-th power
of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing OrdinaryRing
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def descendedAction (q D R S d a W : PTm n) :=
  polynomialMapAction q D R S d a (num 11)
    (descendedTableA q D R S W) (descendedTableB q D R S W) (descendedTableC q D R S W)
ipra_subst descendedAction [subst_polynomialMapAction,subst_descendedTableA,subst_descendedTableB,subst_descendedTableC,num]

theorem descended_scalar_curve_action (p k D I R S U V d a W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (h7 : Γ ⊢[PRAAx] num 7 ≐ p) (index : Γ ⊢[PRAAx] succ I ≐ p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (hw : let c := packetTableContext (pw p k) p D I R S U V d packet
      let w := constantTable c W
      w^2 + 2 = w)
    (ha : let c := packetTableContext (pw p k) p D I R S U V d packet
      constantTable c a ^ 2 = 6 + 3 * constantTable c W)
    (hz : let q := pw p k
      let c := packetTableContext q p D I R S U V d packet
      let z := ramifiedAction q D I R S (actionScalar q D R S one)
      constantTable c z = 2 * constantTable c W - 1) :
    let q := pw p k
    let z := ramifiedAction q D I R S (actionScalar q D R S one)
    Γ ⊢[PRAAx] scalarCurveAction p k D I R S d a z one (descendedAction q D R S d a W) := by
  intro q z
  let c := packetTableContext q p D I R S U V d packet
  let A := descendedTableA q D R S W
  let B := descendedTableB q D R S W
  let C := descendedTableC q D R S W
  let w := constantTable c W
  have ib := descended_table_b_initial (Γ := Γ) q D R S W
  have ra := descended_table_a c W
  have rb := descended_table_b c W
  have rc := descended_table_c c W
  refine .andI (translated_rational_action p k D R S d a z (num 11) A B C hp c.hq c.hF c.hR hd odd
    (descended_table_a_initial _ _ _ _ _) ib
    (descended_certificate c a _ z A B C w hw ha hz ra rb rc)) ?_
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  have hi := packet.andE₂.andE₂.andE₂.andE₁
  have hr := pw_one_le (le_trans Common.one_le_two hp.andE₁) I
  let b : TableContext Γ := ⟨p,I,zero,zero,d,hp.andE₁,hi,hr⟩
  have nil : Γ ⊢[PRAAx] inst2 projectBody z (pairT p I) ≐ coeffZero p I := by
    unfold parameterPacket at packet
    ipra_rcases packet as ⟨pos,hq,div,lo,hI,big,hR,low,root,_⟩
    exact (project_body p I z).eqTrans (project_multiple p q D I R S U _ pos hq div lo hI big hR low root)
  have eq : Γ ⊢[PRAAx] projectJet p I (succ d) (descendedAction q D R S d a W) ≐
      jetMonomial p I (succ d) (succ I) (actionScalar p I zero zero one) :=
    (jet_map_descended c b projectBody (pairT p I) a z A B C w hom h7 nil hd
      (ModularArithmetic.odd_power p k odd) ib ha hz ra rb rc).eqTrans
      (jet_monomial_congr _ _ _ (h7.eqTrans index.eqSymm) (coeff_unit_one p I zero zero hp.andE₁ hi hr).eqSymm)
  ipra_rw [eq] using [subst_jetVanish,subst_entry]
  refine .impI ?_
  exact .andI (jet_monomial_vanish _ _ _ _ _) (jet_monomial_hit _ _ _ _ _ _ .hyp0 (.eqRefl _))

#print axioms descended_scalar_curve_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
