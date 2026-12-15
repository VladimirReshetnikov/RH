import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketTable
import IPRADerivations.Algebra.FiniteSeries.QuarticReturn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicExtensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticSeparation

/-! # The actual degree-32 coefficient test at three

Only positivity of the degree is required. The coefficients come
from the degree-seven curve and the two shifted quadratic extensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeProgram := coeffChain slopeProgram quarticEmbedding

theorem three_table (d S s t : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let u := pred q * primePowerInverse p k two
    let P := quarticRelation q p D s u
    let r := residueRelation q p F P
    let x := quarticData q p D s t u
    let a := threeCoefficients d S s
    let v := pairT a.1 x
    let C := inst2 (coeffChain quarticEmbedding projectBody) a.2 (pairT x (pairT p F))
    Γ ⊢[PRAAx] projectedTable threeProgram p F d v (inertSeries p F r t d C (unit (monicPacket p F r t))) := by
  intro p k q D F u P r x a v C
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have data := three_coefficients d S s hd
  have packet := data.andE₁
  have hq := packet.andE₂.andE₁
  have hD := packet.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have maps := quartic_split_linear q p D S s t u hq hD
  have split := maps.andE₁
  exact packet_table slopeProgram quarticEmbedding q p D _ S _ _ F P t t d a.1 x a.2
    hp packet split.andE₁ split.andE₂.andE₁ split.andE₂.andE₂.andE₁ maps.andE₂.andE₂ data.andE₂

#print axioms three_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
