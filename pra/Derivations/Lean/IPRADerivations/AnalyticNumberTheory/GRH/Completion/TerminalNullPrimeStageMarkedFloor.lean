import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageMarkedThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageNormalized
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # Valuation of a corrected marked row

Factor the correction into the two diagonal counts and the product
over orbit addresses. The threshold then bounds the valuation of
each corrected entry under the same tuple and comparison assumptions.
Identifying this product with the operator contribution is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuationOrder (atLeast_mono)
open RationalPrimeValuation (ratio subst_ratio)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open ModularArithmetic.OppositeResidueLists (minusList)
open EvenPowerSupport (supportTable oriented scales scale_product)
open ClassOneMarks (markedCount)
open ReducedResidues (oppositeCodes dyadicMarks)
open MinorBudget (rowTotal)
open MinorSource (records width)
open MinorSubst (volume)
open SourceEvaluation (fillings)
open SiteRead (tableBounds exactCounts fullLabels orbitLists orbitLengths orbitCodes orbit_marked_count)
open Totient (phi)

variable (a : PrimeStage 1) {Γ : List (Fm PTm 1)}

def orbitCorrection (L i W V : PTm 1) :=
  let b := a.shortStage L i W
  let Q := phi a.D
  let J := orbitLists a.p a.q a.D W
  let k := orbitLengths a.p a.q a.D W (leastExponent a.p L)
  let U := oppositeCodes a.p a.D b.marks
  multiply (ratio a.p (rowTotal U V J k Q) (rowTotal b.marks V J k Q))
    (scales a.p a.q a.D (a.x*a.b) (a.orbitLoss L))

theorem orbit_correction (L i W V : PTm 1) (ok : Γ ⊢[PRAAx] a.valid) :
    let b := a.shortStage L i W
    let J := orbitLists a.p a.q a.D W
    let k := orbitLengths a.p a.q a.D W (leastExponent a.p L)
    let U := oppositeCodes a.p a.D b.marks
    Γ ⊢[PRAAx] a.orbitCorrection L i W V ≐ b.correction U V J k (phi a.D*a.orbitLoss L) := by
  intro b J k U
  let K := a.x*a.b
  let u := a.orbitLoss L
  let Q := phi a.D
  have count : Γ ⊢[PRAAx] markedCount a.q a.D b.marks ≐ markedCount a.q a.D (dyadicMarks a.p a.D) :=
    orbit_marked_count a.p a.q (succ (two*i)) a.D W (leastExponent a.p L) (Common.one_le_succ _)
  have scale : Γ ⊢[PRAAx] scales a.p a.q a.D K u ≐ ratio a.p (K*markedCount a.q a.D b.marks) (Q*u) := by
    ipra_rw [count] using [subst_ratio]
    exact scale_product a.q K u ok.andE₁ ok.andE₂.andE₂.andE₁ (gcd_prime ok.andE₁ ok.andE₂.andE₁)
  let c := rowTotal U V J k Q
  let d := rowTotal b.marks V J k Q
  exact (multiply_congr (.eqRefl (ratio a.p c d)) scale).eqTrans
    (RationalRatioPowers.add _ _ _ _ _ ok.andE₁)

variable {M : PRAModel} {x : M.V}

theorem marked_floor (gen : Generated M x) (L i W S r V G Z j : PTm 1) (P : PTm 2) (k : ZT 1)
    (hq : lt two a.q ∈ theory M x) (rows : minusList a.q a.places ∈ theory M x)
    (hit : dvd a.q (pw a.p (succ (two*i))+one) ∈ theory M x)
    (facts : a.shortFacts L i W ∈ theory M x)
    (columns : tableBounds V r (phi a.D) a.rank ∈ theory M x)
    (hist : exactCounts V a.counts (phi a.D) a.rank ∈ theory M x) :
    let b := a.shortStage L i W
    let A := b.network S r V a.rank
    let T := records A.records (fullLabels r A.Q) V G Z r A.Q a.rank
    let d := a.traceDegree r V a.rank G Z
    let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d (volume A.Q a.rank r) P
    lt j A.words ∈ theory M x →
    tupleFits A.Q A.base A.records j ∈ theory M x →
    LiftSubst.Theta.comparison A (theory M x) a.rank (a.branch.denominator a.p) d P →
    zle k (a.markedLower L i W r V G Z) ∈ theory M x →
    atLeast a.p k (multiply (a.orbitCorrection L i W V) (entry R j)) ∈ theory M x := by
  intro b A T d R hj fits compare low
  let m := leastExponent a.p L
  let H := oriented a.p a.D (orbitCodes a.p a.q a.D W m)
  let U := oppositeCodes a.p a.D b.marks
  let J := orbitLists a.p a.q a.D W
  let n := orbitLengths a.p a.q a.D W m
  obtain ⟨_,validStage,_,swap,sel⟩ := facts
  have ok : a.valid ∈ theory M x := validStage
  have marks : (b.marks ≐ supportTable a.p a.q (succ (two*i)) a.D H) ∈ theory M x := by
    ipra_derive []
    exact .eqRefl _
  let c := b.correction U V J n (A.Q*a.orbitLoss L)
  have bound : atLeast a.p (a.markedLower L i W r V G Z)
      (multiply c (entry R j)) ∈ theory M x :=
    b.normalized_product gen S r V G Z j U J n m i H (A.Q*a.orbitLoss L) P
      ok hq rows hit marks columns hist sel swap hj fits compare
  ipra_derive [ok,low,bound]
  ipra_rw [a.orbit_correction L i W V ok] using [subst_atLeast,subst_multiply]
  exact atLeast_mono low bound

#print axioms orbit_correction
#print axioms marked_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
