import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces

/-!
# The terminal comparison is one scalar inequality

`PrimeRemainderPairedNearBound.terminalComparisons` is the only mathematical hypothesis of the cofinal
near bound `PrimeRemainderCofinalPlaces.near_bound_with_computed_places`. It is a conjunction of a rank
fraction, a rounding reserve and the two rows `upperVolume`, `lowerVolume` of
`TerminalSignedComparison`. Its arguments `r dim height vp vm gp gm eu el` (selected rank, target
dimension, main amount, the two halves of the signed volume and of the gain, the two rounding errors)
are arbitrary terms: the formula does not say that they are the rank, volume or gain of any lattice.

Write `T`, `W`, `U` for the three terms that the formula builds from the near and far prime remainders
(`leftAmount`, `rightAmount`, `lossUnit` below; `T` collects the positive near remainder with the
negative far remainders, `W` the opposite signs, and `U` is the loss unit
`φ(q) · c · logB⁴ · (D · u · F · G)`). This module derives, for arbitrary terms in an arbitrary context:

* `terminal_of_scalar`: `T ≤ W + 10·U` gives `terminalComparisons` at `r = dim = 1`,
  `height = gp = gm = eu = el = 0`, `vm = T`, `vp = W + U`. At these values the rank fraction, the
  reserve and the upper row hold identically and the lower row is the assumed inequality.
* `scalar_of_terminal`: conversely, `terminalComparisons` at any arguments with `1 ≤ r ≤ dim`,
  `5 ≤ level` and a positive selected cutoff gives `T ≤ W + 11·U`. This is
  `TerminalSignedComparison.main_inequality_from_original_rank` read at the same three terms.
* `near_bound_of_scalar`: the cofinal near bound `n^t · E^(2t) ≤ D^(2t) · n` from the two source
  guards, the cutoff floor `cutoffWithPlaces`, `1 ≤ M`, and the scalar inequality `T ≤ W + 10·U` at the
  computed places, selected cutoff, conductor and weight base.

Hence the common-determinant branch of the completion plan (work packages A1 to C4) has to deliver
exactly one inequality between explicit terms. The lattice, its covolume, the selected family and the
height are means of proving that inequality and do not occur in it.

Nothing here proves the scalar inequality. It is the hypothesis `scalar` of `near_bound_of_scalar`,
and it is the arithmetic form of the main inequality of the source proof at the selected far cutoff.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalScalarReduction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces
  (cutoffWithPlaces fixedPlaces near_bound_with_computed_places totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalSignedComparison (lowerVolume main_inequality_from_original_rank upperVolume)

/-- The left amount `T` of the terminal comparison: the positive near remainder and the negative far
remainders at the selected cutoff, cleared of all denominators and scaled by the rank denominator. -/
def leftAmount (s : Inputs) (u c n m logDen : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let cn := scalarAt f.centerNeg x
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let M := remainderNeg df y (scalarAt f.centerPos x)
  let R := remainderPos dg y (scalarAt g.centerNeg x)
  let D := remainderDen near x
  let J := u*(m*pw logDen (num 4))
  J*(u*F*G*remainderPos near x cn+D*(u*G*M+c*F*R))

/-- The right amount `W` of the terminal comparison: the same expression with all signs exchanged. -/
def rightAmount (s : Inputs) (u c n m logDen : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let cp := scalarAt f.centerPos x
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let P := remainderPos df y (scalarAt f.centerNeg x)
  let S := remainderNeg dg y (scalarAt g.centerPos x)
  let D := remainderDen near x
  let J := u*(m*pw logDen (num 4))
  J*(u*F*G*remainderNeg near x cp+D*(u*G*P+c*F*S))

/-- The loss unit `U` of the terminal comparison. -/
def lossUnit (s : Inputs) (u c n logB : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let D := remainderDen near x
  (phi (scalarAt near.modulus x)*c*pw logB (num 4))*(D*u*F*G)

section Rows

variable {k : ℕ} {Δ : List (Fm PTm k)}

/-- The four conjuncts of the terminal comparison at rank and dimension one, with no main amount, gain
or rounding error, and with the volume halves `W + U` and `T`. -/
theorem scalar_rows (N level T W U : PTm k) (h : Δ ⊢[PRAAx] le T (W+num 10*U)) :
    Δ ⊢[PRAAx] le ((two*(N*N)*level)*one) ((two*(N*N)*level+one)*one) ⋏
      le (num 10*(zero+zero)) (one*U) ⋏ upperVolume one zero U T W (W+U) T zero zero zero ⋏
      lowerVolume one one zero U (W+U) T zero zero zero := by
  have rank : Δ ⊢[PRAAx] le ((two*(N*N)*level)*one) ((two*(N*N)*level+one)*one) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_add_right (two*(N*N)*level) one)
  have reserve : Δ ⊢[PRAAx] le (num 10*(zero+zero)) (one*U) :=
    le_congr (by ipra_ring) (by ipra_ring) (zero_le U)
  have upper : Δ ⊢[PRAAx] upperVolume one zero U T W (W+U) T zero zero zero := by
    unfold upperVolume
    exact le_of_eq_add (d := zero) (by ipra_ring)
  have lower : Δ ⊢[PRAAx] lowerVolume one one zero U (W+U) T zero zero zero := by
    unfold lowerVolume
    exact le_congr (by ipra_ring) (by ipra_ring) h
  exact .andI rank (.andI reserve (.andI upper lower))

end Rows

variable {Γ : List (Fm PTm 1)}

/-- **The scalar inequality gives the terminal comparison.** -/
theorem terminal_of_scalar (s : Inputs) (u c n m logB logDen level : PTm 1)
    (h : Γ ⊢[PRAAx] le (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen+num 10*lossUnit s u c n logB)) :
    Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen one one level zero
      (rightAmount s u c n m logDen+lossUnit s u c n logB) (leftAmount s u c n m logDen)
      zero zero zero zero :=
  scalar_rows (selectedCutoff s u c) level (leftAmount s u c n m logDen)
    (rightAmount s u c n m logDen) (lossUnit s u c n logB) h

/-- **The terminal comparison gives the scalar inequality** with the constant eleven, at any selected
rank, target dimension, main amount, volume, gain and rounding errors. -/
theorem scalar_of_terminal (s : Inputs)
    (u c n m logB logDen r dim level height vp vm gp gm eu el : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hN : Γ ⊢[PRAAx] le one (selectedCutoff s u c))
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (terminal : Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height
      vp vm gp gm eu el) :
    Γ ⊢[PRAAx] le (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen+num 11*lossUnit s u c n logB) :=
  main_inequality_from_original_rank hr hrv hN hLevel terminal.andE₁ terminal.andE₂.andE₁
    terminal.andE₂.andE₂.andE₁ terminal.andE₂.andE₂.andE₂

/-- **The cofinal near bound from the scalar inequality.** Beyond the cutoff floor, the positive part
`E` of the centred near remainder satisfies `n^t · E^(2t) ≤ D^(2t) · n` as soon as the cleared near and
far amounts at the computed places and the selected far cutoff satisfy `T ≤ W + 10·U`. -/
theorem near_bound_of_scalar (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (scalar : let config := atNear s n t
      let u := length (fixedPlaces s n t)
      let c := totalPlaceCount n
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] le (leftAmount config u c n (nearRank n) (logDenominator M N))
        (rightAmount config u c n (nearRank n) (logDenominator M N)+
          num 10*lossUnit config u c n (logNumerator M q N))) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  let u := length (fixedPlaces s n t)
  let c := totalPlaceCount n
  let N := selectedCutoff config u c
  let q := conductor s.leftModulus n
  exact near_bound_with_computed_places s n t M one one zero
    (rightAmount config u c n (nearRank n) (logDenominator M N)+
      lossUnit config u c n (logNumerator M q N))
    (leftAmount config u c n (nearRank n) (logDenominator M N)) zero zero zero zero
    srcF srcG large hM (le_refl one) (le_refl one)
    (terminal_of_scalar config u c n (nearRank n) (logNumerator M q N) (logDenominator M N)
      (weightBase q N) scalar)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalScalarReduction
