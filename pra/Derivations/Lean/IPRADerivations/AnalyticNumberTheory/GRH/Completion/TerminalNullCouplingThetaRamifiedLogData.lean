import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogRowsSecond
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedQuadraticRemainder
import IPRADerivations.Algebra.FiniteSeries.JetEulerDilationMonomial

/-! # Correction tests from the ramified logarithm

Use the logarithmic second derivative above degree two. The Gaussian
coefficient supplies the exceptional row directly. Adding a quadratic
term to the proposed logarithm can therefore adjust its projection
without disturbing any of the comparisons used in higher degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_log_rows_add_quadratic (p k D R S d a h H γ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (eq : Γ ⊢[PRAAx] ramifiedLogSecondEquation p k D R S d a H) :
    let q := pw p k
    let J := jetAdd q D (succ d) H (jetMonomial q D (succ d) two γ)
    Γ ⊢[PRAAx] ramifiedLogRows q p D R S (slopeData p k D R S d a h) d J := by
  dsimp only
  unfold ramifiedLogRows
  ipra_enter [hj,high] with [hp,hq,hD,hR,eq] using [subst_prime,pw,subst_slopeData,
    subst_ramifiedLogSecondEquation,subst_jetAdd,subst_jetMonomial]
  ipra_scope j sh Δ shifting [p,k,D,R,S,d,H,γ]
  let q := pw p' k'
  have drop := jet_euler_second_act_dilation_add_monomial q D' R' S' (succ d') p'
    (generatorPower q D' R' S' (p'+one)) H' two γ' j
    (le_trans Common.one_le_two hq) hD hj (Common.ne_of_lt high)
  exact ramified_log_row_second_at _ _ _ _ _ _ _ _ _ _ hp hq hD hR hj high
    (drop.eqTrans (entry_congr eq (.eqRefl j)))

theorem ramified_log_data (p d D I R S U V a h C Y H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ CurveBranch.ramified.rawSeries p I d C Y)
    (eq : let y := slopeData p (d+d) D R S d a h
      Γ ⊢[PRAAx] ramifiedLogRows (pw p (d+d)) p D R S y d H)
    (low : let y := slopeData p (d+d) D R S d a h
      Γ ⊢[PRAAx] lt two (succ d) ⟶
        slopeRemainder .ramified (pw p (d+d)) p D I R S V d y C Y two) :
    let s := CurveBranch.ramified
    Γ ⊢[PRAAx] slopeTests p d D R S a h (s.period p) ⋏
      projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
        (s.reducedSeries p I zero zero d C Y) := by
  have rows := ramified_log_remainders _ _ _ _ _ _ _ _ _ _ _ _ hp wide packet h₃ read eq low
  exact .andI (checks_of_remainders .ramified _ _ _ _ _ _ _ _ _ _ _ rows)
    (table_of_remainders .ramified _ _ _ _ _ _ _ _ _ _ _ _ hp packet rows)

theorem ramified_log_data_of_quadratic (p d D I R S U V a h A H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hh : let q := pw p (d+d)
      Γ ⊢[PRAAx] h ≐ monicMul q D R S (generatorPower q D R S (pred p)) A)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐
      CurveBranch.ramified.rawSeries p I d (scalarVector p I two A) (unit (monicPacket p I zero zero)))
    (eq : let y := slopeData p (d+d) D R S d a h
      Γ ⊢[PRAAx] ramifiedLogRows (pw p (d+d)) p D R S y d H) :
    let s := CurveBranch.ramified
    Γ ⊢[PRAAx] slopeTests p d D R S a h (s.period p) ⋏
      projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
        (s.reducedSeries p I zero zero d (scalarVector p I two A) (unit (monicPacket p I zero zero))) := by
  refine ramified_log_data p d D I R S U V a h _ _ H hp wide packet h₃ read eq (.impI ?_)
  exact ramified_quadratic_remainder p d D I R S U V a h A hp.wk wide.wk packet.wk odd.wk hh.wk Prf.hyp0

#print axioms ramified_log_rows_add_quadratic
#print axioms ramified_log_data
#print axioms ramified_log_data_of_quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
