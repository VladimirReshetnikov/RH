import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassSmooth

/-! Relate the actual positive class-one gain to the three canonical
smoothed remainder numerators at the same harmonic observation. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassNumerator

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalGainTranspose (classOne)
open TerminalGainClassFold (unitRows)
open TerminalGainPlaceMembership (distinct)
open TerminalGainSelectedCount (members)
open TerminalGainPlaceColumn (weights)
open TerminalGainClassSmooth (smoothing)
open PrimeRemainderHarmonicBound (smoothedNumerator)
open PrimeRemainderPlaceWeights (offWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The near contribution has positive sign and the far class-one
contribution has negative sign. The unrestricted far contribution
is counted once per class-one place. -/
theorem balance (s : SourceData) (w : PTm 2) (M L : PTm 1) (c y : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt s.twist y))
    (odd : Γ ⊢[PRAAx] par (scalarAt s.twist y) ≐ one)
    (hq : Γ ⊢[PRAAx] le (num 3) (scalarAt s.modulus y))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt s.conductor y))
    (hdiv : Γ ⊢[PRAAx] dvd (scalarAt s.modulus y) (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (divB : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (read : Γ ⊢[PRAAx] scalarAt s.conductor y ≐ c*scalarAt s.modulus y)
    (units : Γ ⊢[PRAAx] unitRows (scalarAt s.modulus y) (scalarAt s.conductor y))
    (injective : Γ ⊢[PRAAx] distinct (scalarAt s.places y))
    (selectedRows : Γ ⊢[PRAAx] members (scalarAt s.modulus y) (scalarAt s.conductor y) (scalarAt s.places y))
    (logs : Γ ⊢[PRAAx] weights w wt (scalarAt s.far y) y (pairT (scalarAt M y) (fact (scalarAt L y)))) :
    let X := scalarAt s.near y
    let N := scalarAt s.far y
    let b := scalarAt s.base y
    let l := length (scalarAt s.places y)
    let W := offWeight X N b
    let E := smoothedNumerator (smoothing true true s M L) y
    let F := smoothedNumerator (smoothing true false s M L) y
    let G := smoothedNumerator (smoothing false false s M L) y
    Γ ⊢[PRAAx] fact X*(classOne s w N y+l*(W*F)) ≐
      c*(fact X*(W*G))+l*((fact N*b)*E) := by
  intro X N b l W E F G
  let z := pairT (scalarAt M y) (fact (scalarAt L y))
  let P := pairT y z
  let q := ap2 (sumF (TerminalGainClassFold.body false false s wt)) N P
  let t := ap2 (sumF (TerminalGainClassFold.body true true s wt)) N P
  have Q := le_trans Common.one_le_two hQ
  have places := TerminalGainPlaceAggregate.place_first true s w wt y z hd odd Q hx hN hb divB logs
  have folded := TerminalGainClassFold.balance s wt c y z hq hQ hdiv hx hN hb divB read units injective selectedRows
  have far := TerminalGainClassSmooth.far true s M L y Q hx hN hb divB
  have full := TerminalGainClassSmooth.far false s M L y Q hx hN hb divB
  have near := TerminalGainClassSmooth.near s M L y hx hN
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl (fact X)) folded).eqTrans ?_)
  · exact congrMul (.eqRefl _) (congrAdd places (congrMul (.eqRefl l) far.eqSymm))
  · have gather : Γ ⊢[PRAAx] fact X*(c*q+l*t) ≐ c*(fact X*q)+l*(fact X*t) := by ipra_ring
    exact gather.eqTrans
      (congrAdd (congrMul (.eqRefl c) (congrMul (.eqRefl (fact X)) full)) (congrMul (.eqRefl l) near))

#print axioms balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassNumerator
