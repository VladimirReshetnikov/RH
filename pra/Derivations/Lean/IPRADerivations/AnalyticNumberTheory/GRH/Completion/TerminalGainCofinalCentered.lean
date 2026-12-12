import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCofinalReadback

/-! Read the gain against the centered near and far sums with the
common cutoff factorials cleared. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalCentered

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderHarmonicBound (logNum remainderNeg remainderPos smoothedNumerator)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainCofinalSource (data ready)
open TerminalGainClassSmooth (smoothing)
open TerminalOriginalGainTranspose (classOne)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

private theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

theorem balance (s : Inputs) (x t B P M L Hpos Hneg Cpos Cneg : PTm 1)
    (guards : Γ ⊢[PRAAx] ready (data s x t B P) (totalPlaceCount x)) :
    let z := data s x t B P
    let y : PTm 1 := var 0
    let N := z.far
    let b := z.base
    let k := phi z.modulus
    let u := length z.places
    let c := totalPlaceCount x
    let H := x*fact x
    let K := N*fact N
    let Xlog := logNum M (fact L) x
    let Nlog := logNum M (fact L) N
    let dNear := smoothing true true z M L
    let dFar := smoothing true false z M L
    let dFull := smoothing false false z M L
    let positive := u*K*remainderPos dNear y Hneg+
      H*(u*remainderNeg dFar y Hpos+c*k*remainderPos dFull y Cneg)
    let negative := u*K*remainderNeg dNear y Hpos+
      H*(u*remainderPos dFar y Hneg+c*k*remainderNeg dFull y Cpos)
    let logPos := H*K*(u*Xlog+c*k*(Nlog+Cpos))
    let logNeg := H*K*(u*Nlog+c*k*Cneg)
    Γ ⊢[PRAAx] (k*(N*fact x))*classOne z (column M L) N y+b*(negative+logNeg) ≐
      b*(positive+logPos) := by
  intro z y N b k u c H K Xlog Nlog dNear dFar dFull positive negative logPos logNeg
  have raw := TerminalGainCofinalReadback.class_balance s x t B P M L guards
  have priced := TerminalGainClassCentered.priced H K k u c b (classOne z (column M L) N y)
    (smoothedNumerator dNear y) (smoothedNumerator dFar y) (smoothedNumerator dFull y) Xlog Nlog Nlog
    Hpos Hneg Cpos Cneg (N*fact x) raw
  dsimp only at priced
  dsimp only [positive,negative,remainderPos,remainderNeg,y]
  simp only [at_variable]
  change Γ ⊢[PRAAx]
    (k*(N*fact x))*classOne z (column M L) N y+
       b*((u*K*(H*(Xlog+k*Hpos))+H*(u*(k*(smoothedNumerator dFar y+K*Hneg))+
          c*k*(K*(Nlog+phi one*Cpos))))+logNeg) ≐
     b*((u*K*(k*(smoothedNumerator dNear y+H*Hneg))+H*(u*(K*(Nlog+k*Hpos))+
       c*k*(phi one*(smoothedNumerator dFull y+K*Cneg))))+logPos)
  have trivialTotient : Γ ⊢[PRAAx] phi one ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.phi_one
  ipra_rw* [trivialTotient,one_mul]
  exact priced

#print axioms balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalCentered
