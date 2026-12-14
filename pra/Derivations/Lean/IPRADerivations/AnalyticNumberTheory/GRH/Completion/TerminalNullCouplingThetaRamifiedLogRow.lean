import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogRemainders

/-! # Transport of the ramified logarithmic rows

The scaled comparison recovers the same quotient as in the inert
case, with period p−1. Only rows above degree two use that comparison.
Keep the exceptional quadratic row as a separate input. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedLogRow (q p D R S y j A : PTm n) :=
  let t := p * pred j
  let C := generatorPower q D R S (p+one)
  let B := slopeTarget q p D R S (CurveBranch.ramified.period p) y j
  scalarVector q D t (scalarVector q D (inst2 derivativeWeight j p) (monicMul q D R S C A)) ≐
    scalarVector q D t B
ipra_subst ramifiedLogRow [subst_scalarVector,subst_inst2,subst_monicMul,subst_generatorPower,
  subst_slopeTarget,CurveBranch.subst_period]

def ramifiedLogRows (q p D R S y d H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶ lt two (var 0) ⟶
    ramifiedLogRow (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift R) (Syn.shift S)
      (Syn.shift y) (var 0) (entry (Syn.shift H) (var 0)))
ipra_subst ramifiedLogRows [subst_ramifiedLogRow,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem ramified_log_row_result (p d D I R S U V y j A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le two j)
    (hd : Γ ⊢[PRAAx] le j d)
    (row : Γ ⊢[PRAAx] ramifiedLogRow (pw p (d+d)) p D R S y j A)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ E) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] slopeResult q p D I R S V j
      (slopeTarget q p D R S (CurveBranch.ramified.period p) y j) E := by
  have red := slope_target_reduced (pw p (d+d)) p D R S (CurveBranch.ramified.period p) y j
    (le_trans Common.one_le_two packet.andE₂.andE₁)
  have pos := Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le hj) hj)
  refine slope_result_small p d D I R S U V j _ E A (p*pred j) hp wide packet hj hd red
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) pos) ?_ row read
  exact lt_congr (congrMul (derivative_weight_mul p j hj).eqSymm (.eqRefl _)) (.eqRefl _)
    (PrimePowerCancellation.consecutive_scaled_lt p d j h₃ hj hd)

theorem ramified_log_row_remainder (p d D I R S U V y C X j A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (high : Γ ⊢[PRAAx] lt two j)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ entry (CurveBranch.ramified.rawSeries p I d C X) j)
    (eq : Γ ⊢[PRAAx] ramifiedLogRow (pw p (d+d)) p D R S y j A) :
    Γ ⊢[PRAAx] slopeRemainder .ramified (pw p (d+d)) p D I R S V d y C X j := by
  have red := raw_series_high .ramified p I d C X j (le_trans Common.one_le_two packet.andE₁) hj high
  exact ramified_log_row_result p d D I R S U V y j A _ hp wide packet h₃ (le_of_lt high)
    (Common.le_of_lt_succ hj) eq (read.eqTrans red.eqSymm)

theorem ramified_log_remainders (p d D I R S U V y C X H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ CurveBranch.ramified.rawSeries p I d C X)
    (eq : Γ ⊢[PRAAx] ramifiedLogRows (pw p (d+d)) p D R S y d H)
    (low : Γ ⊢[PRAAx] lt two (succ d) ⟶
      slopeRemainder .ramified (pw p (d+d)) p D I R S V d y C X two) :
    Γ ⊢[PRAAx] slopeRemainders .ramified (pw p (d+d)) p D I R S V d y C X := by
  unfold slopeRemainders
  ipra_enter [hj,lo] with [hp,wide,packet,h₃,read,eq,low] using [subst_prime,subst_parameterPacket,
    subst_projectJet,CurveBranch.subst_rawSeries,subst_ramifiedLogRows,subst_slopeRemainder,pw]
  ipra_scope j sh Δ shifting [p,I,d,H]
  ipra_cases (lt_or_eq_of_le lo) as [high,second] with [hp,wide,packet,h₃,hj,read,eq,low]
  · ipra_specialize eq at j as row with [hj,high] using [ramifiedLogRows,subst_ramifiedLogRow,subst_entry]
    exact ramified_log_row_remainder _ _ _ _ _ _ _ _ _ _ _ _ (entry H' j) hp wide packet h₃ hj high
      ((project_jet_at p' I' (succ d') H' j hj).eqSymm.eqTrans (entry_congr read (.eqRefl j))) row
  · ipra_rw [second.eqSymm] using [subst_slopeRemainder]
    exact low.impE (lt_congr second.eqSymm (.eqRefl _) hj)

#print axioms subst_ramifiedLogRow
#print axioms subst_ramifiedLogRows
#print axioms ramified_log_row_result
#print axioms ramified_log_row_remainder
#print axioms ramified_log_remainders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
