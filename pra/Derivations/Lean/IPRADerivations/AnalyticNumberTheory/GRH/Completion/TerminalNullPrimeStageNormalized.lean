import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageProduct

/-! # Normalize the comparison by a ratio of prime powers

For each filling, remove its two diagonal counts and its singleton
contribution. The loss from the operator is a common denominator.
Realizing this particular multiplier by a transfer remains separate. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open RationalPrimeValuation (value_ratio nonzero_right nonzero)
open RationalArithmetic (multiply)
open RationalPrimeSumFloor (atLeast)
open MinorSubst (volume)
open SiteRead (tableBounds exactCounts fullLabels aligned)
open MinorSource (records width)
open MinorBudget (rowTotal)
open SourceEvaluation (fillings)
open TerminalNullChoice.Stage (columnOffset)
open ModularArithmetic.OppositeResidueLists (minusList)
open PrimeRemainderPlaceWeights (offWeight)
open EvenPowerSupport (supportTable supportCount)
open ClassOneMarks (markedCount)
open Totient (phi)

variable {M : PRAModel} {x : M.V} (a : PrimeStage 1)

def correction (U V J k loss : PTm 1) :=
  RationalPrimeValuation.ratio a.p
    (rowTotal U V J k (phi a.D) + a.x*a.b*markedCount a.q a.D a.marks)
    (rowTotal a.marks V J k (phi a.D) + loss)

theorem normalized_product (gen : Generated M x) (S t V G Z i U J k r j H loss : PTm 1) (L : PTm 2)
    (ok : a.valid ∈ theory M x)
    (hq : lt two a.q ∈ theory M x) (rows : minusList a.q a.places ∈ theory M x)
    (hit : dvd a.q (pw a.p (succ (two*j))+one) ∈ theory M x)
    (marks : (a.marks ≐ supportTable a.p a.q (succ (two*j)) a.D H) ∈ theory M x)
    (columns : tableBounds V t (phi a.D) a.rank ∈ theory M x)
    (hist : exactCounts V a.counts (phi a.D) a.rank ∈ theory M x)
    (sel : aligned a.marks U J k (phi a.D) r ∈ theory M x) :
    let A := a.network S t V a.rank
    let T := records A.records (fullLabels t A.Q) V G Z t A.Q a.rank
    let d := a.traceDegree t V a.rank G Z
    let X := volume A.Q a.rank t
    let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d X L
    let cost := slotCost a.p A.Q a.rank d
    let B := columnOffset a.m a.h a.j a.g
    let err := r*(offWeight a.x a.N a.b+B)*supportCount a.p a.q (succ (two*j)) a.D H
    exchangeFamily A.forward a.marks U A.Q A.r ∈ theory M x →
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    LiftSubst.Theta.comparison A (theory M x) a.rank (a.branch.denominator a.p) d L →
    atLeast a.p (a.lower (cost+loss) err)
      (multiply (a.correction U V J k loss) (entry R i)) ∈ theory M x := by
  intro A T d X R cost B err swap hi fits compare
  let c := a.correction U V J k loss
  let w := a.fillingCost S t V
  have rank : le a.rank a.rank ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  have fees : le w w ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  have base := a.comparison_product gen S t V a.rank G Z i w c L ok rank columns hist hi fits fees compare
  have facts : a.priced S t V a.rank G Z w ∈ theory M x := by
    ipra_derive [ok,columns,hist]
    exact a.price_at_records S t V a.rank G Z w ok (le_refl _) columns hist
  obtain ⟨prime,permutation,_⟩ := facts
  have hp : Primes.prime a.p ∈ theory M x := prime
  have perm : A.permutation ∈ theory M x := permutation
  let y := multiply c (entry R i)
  change nonzero y ∈ theory M x →
    zle (a.lower (cost+loss) err) (RationalPrimeValuation.value a.p y) ∈ theory M x
  intro nz
  have bound : zle (RationalPrimeValuation.value a.p c + a.lower cost w)
      (RationalPrimeValuation.value a.p y) ∈ theory M x := base nz
  ipra_derive [ok,hq,rows,hit,marks,columns,hist,sel,perm,swap,hi,nz,hp,bound]
  have paid := a.adjusted_cost S t V G Z d X i U J k r L j H cost (cost+loss)
    (RationalPrimeValuation.value a.p c) ok hq rows hit marks columns hist sel perm swap hi
    (nonzero_right nz) (by
      let u := rowTotal U V J k (phi a.D)
      let v := rowTotal a.marks V J k (phi a.D)
      let q := a.x*a.b*markedCount a.q a.D a.marks
      have rat := value_ratio a.p (u+q) (v+loss) hp
      change _ ⊢[PRAAx] zle (ZT.ofNat u - ZT.ofNat v + ZT.ofNat (q+cost))
        (RationalPrimeValuation.value a.p (RationalPrimeValuation.ratio a.p (u+q) (v+loss)) +
          ZT.ofNat (cost+loss))
      ipra_zle 0 with ZT.toZ_eq rat.andE₂)
  change _ ⊢[PRAAx] zle (ZT.ofNat (w+cost) - RationalPrimeValuation.value a.p c)
    (ZT.ofNat (err+(cost+loss))) at paid
  have finish {Γ : List (Fm PTm 1)} {v t : ZT 1}
      (costs : Γ ⊢[PRAAx] zle (ZT.ofNat (w+cost) - v) (ZT.ofNat (err+(cost+loss))))
      (raw : Γ ⊢[PRAAx] zle (v + a.lower cost w) t) :
      Γ ⊢[PRAAx] zle (a.lower (cost+loss) err) t := by
    unfold lower at raw ⊢
    ipra_zle [] zsl costs + zsl raw
  exact finish paid bound

#print axioms normalized_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
