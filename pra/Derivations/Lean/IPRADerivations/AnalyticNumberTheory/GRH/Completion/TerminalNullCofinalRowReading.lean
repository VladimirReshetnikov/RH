import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageAtTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalFixedStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageMarkedFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageAugmentedProduct
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Reading one factor of a product at a fixed prime

A reading supplies a fitting word, the filling, and the comparison
of the theta coefficients on the network with the exact last digit
of the trace degree. The short route
includes the orbit correction in the rational factor. The auxiliary
route uses the unmarked row with a common valuation credit. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalPrimeSumFloor (atLeast floor_of_equal)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.PowerCutoff (cutoff)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff mem_imp_iff)
open LeanProofs.IPRA.Foundations.PermutationIncidence (constantOn constant_of_zero)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement)
open TerminalNullFrame (PrimeStage slotCost tupleFits)
open TerminalNullFrame.LiftSubst.Theta (comparison)
open TerminalNullFrame.MinorSource (records width)
open TerminalNullFrame.MinorSubst (volume)
open TerminalNullFrame.SiteRead (tableBounds exactCounts fullLabels)
open TerminalNullFrame.SourceEvaluation (fillings)
open TerminalOriginalPrimeExponent (SourceData)
open Totient (phi)

inductive LiftRoute
  | ramified | ordinary | marked | auxiliary

namespace LiftRoute

def applies (z : SourceData) (p : PTm 1) : LiftRoute → Fm PTm 1
  | ramified => p ≐ z.twist
  | ordinary => ordinaryRate z p
  | marked => shortRate z p
  | auxiliary => neg (p ≐ z.twist)

def units (z : SourceData) := phi z.conductor * (z.near*z.base)

def target (z : SourceData) (p : PTm 1) : LiftRoute → ZT 1
  | auxiliary => z.primeThreshold p - ZT.ofNat (collisionCredit p (units z))
  | _ => z.primeThreshold p

def stage (z : SourceData) (p j : PTm 1) (route : LiftRoute) :=
  z.primeStage p (match route with | ramified => .ramified | _ => .inert)
    (rankIncrement z.near) j (halfGap z.near) zero (cutoff z.far p)

def reads (Ω : Set (Fm PTm 1)) (a : PrimeStage 1) (S r V G Z n : PTm 1)
    (F : PTm 2) (y : PTm 1) (correct : PTm 1 → PTm 1) : Prop :=
  let A := a.network S r V a.rank
  let T := records A.records (fullLabels r A.Q) V G Z r A.Q a.rank
  let d := a.traceDegree r V a.rank G Z
  let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d (volume A.Q a.rank r) F
  lt n A.words ∈ Ω ∧ tupleFits A.Q A.base A.records n ∈ Ω ∧
    comparison A Ω a.rank (a.branch.denominator a.p) d F ∧
    rationalEq y (correct (entry R n)) ∈ Ω

def factor (Ω : Set (Fm PTm 1)) (z : SourceData) (p j y : PTm 1) (route : LiftRoute) : Prop :=
  let i := half (OppositeOrder.order p z.modulus)
  ∃ (S r V G Z n W : PTm 1) (F : PTm 2),
    let a := (route.stage z p j).atTrace r V G Z
    tableBounds V r (phi z.conductor) a.rank ∈ Ω ∧
    exactCounts V a.counts (phi z.conductor) a.rank ∈ Ω ∧
    match route with
    | marked => reads Ω (a.shortStage z.lifts i W) S r V G Z n F y
        (multiply (a.orbitCorrection z.lifts i W V))
    | _ => reads Ω a S r V G Z n F y id

variable {M : PRAModel} {x : M.V}

private theorem plain_floor (gen : Generated M x) (a : PrimeStage 1) (S r V G Z n y : PTm 1)
    (F : PTm 2) (k : ZT 1) (hp : Primes.prime a.p ∈ theory M x)
    (ok : a.valid ∈ theory M x) (off : a.marks = zero)
    (columns : tableBounds V r (phi a.D) a.rank ∈ theory M x)
    (hist : exactCounts V a.counts (phi a.D) a.rank ∈ theory M x)
    (row : reads (theory M x) a S r V G Z n F y id)
    (low : zle k (a.lower (slotCost a.p (phi a.D) a.rank (a.traceDegree r V a.rank G Z)) zero) ∈
      theory M x) : atLeast a.p k y ∈ theory M x := by
  have unmarked : constantOn a.marks (phi a.D) zero ∈ theory M x := by
    rw [off]
    ipra_derive []
    exact constant_of_zero _ (.eqRefl _)
  obtain ⟨hn,fits,theta,eq⟩ := row
  have bound := a.unmarked_floor gen S r V G Z n F k ok unmarked columns hist hn fits theta low
  ipra_derive [hp,eq,bound]
  exact floor_of_equal a.p y _ k hp eq bound

theorem factor_floor (gen : Generated M x) (s : Inputs) (u t B P p j y : PTm 1)
    (route : LiftRoute) (cfg : activeData s u t B P p ∈ theory M x)
    (hj : lt j (data s u t B P).lifts ∈ theory M x) :
    let z := data s u t B P
    route.applies z p ∈ theory M x →
    route.factor (theory M x) z p j y →
    atLeast p (route.target z p) y ∈ theory M x := by
  intro z mode row
  obtain ⟨S,r,V,G,Z,n,W,F,columns,hist,word⟩ := row
  have hp := (mem_and_iff.mp (ipra_fact [cfg] => fixed_prime_cases s u t B P p cfg)).1
  have facts := ipra_fact [cfg,hj,columns,hist] =>
    fixed_stage s u t B P p j W r V G Z cfg hj
      (.ofTrace z p (rankIncrement u) j (halfGap u) r V G Z columns hist) columns hist
  simp only [mem_and_iff,mem_imp_iff] at facts
  obtain ⟨hq,minus,ram,inert⟩ := facts
  let a := (stage z p j ordinary).atTrace r V G Z
  cases route with
  | ramified =>
    obtain ⟨ok,low⟩ := ram mode
    exact plain_floor gen ((stage z p j ramified).atTrace r V G Z) S r V G Z n y F _
      hp ok rfl columns hist word low
  | ordinary =>
    obtain ⟨ok,_,full,_⟩ := inert mode.1
    exact plain_floor gen a S r V G Z n y F _ hp ok rfl columns hist word (full mode)
  | auxiliary =>
    obtain ⟨ok,low,_⟩ := inert mode
    exact plain_floor gen a S r V G Z n y F _ hp ok rfl columns hist word low
  | marked =>
    obtain ⟨_,_,_,special⟩ := inert mode.1
    obtain ⟨short,low⟩ := special mode
    obtain ⟨hn,fits,theta,eq⟩ := word
    let i := half (OppositeOrder.order p z.modulus)
    have bound := a.marked_floor gen z.lifts i W S r V G Z n F (z.primeThreshold p)
      hq minus mode.2.2.2.2 short columns hist hn fits theta low
    ipra_derive [hp,eq,bound]
    exact floor_of_equal p y _ (z.primeThreshold p) hp eq bound

#print axioms factor_floor

end LiftRoute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
