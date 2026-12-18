import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFactors

/-! # The inverse Hecke value of one lift

A main pair contributes a squared norm, a projected pairing, two
copies of a ramified inverse and the reciprocal test pairing. The
product uses k/2 main pairs and 5m further ramified pairs, then squares
all the ratios. Keep the exact ramified cost N T until after summing,
so the difference from the denominator budget remains available for
changes of scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open SignedPrimeHeight (Family Scale bound combine of_primes product square)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

structure InverseRows where
  norm : Family
  projection : Family
  auxiliary : Family
  pairing : Family
  ramified : Family

namespace InverseRows

variable (A : InverseRows)

/-- The four main-pair bounds and the ramified terms, before using the gap identity. -/
def tests (s : Scale) (n m N T β J P : PTm 1) :=
  A.norm.each s n (ZT.ofNat β-ZT.ofNat J) ⋏
  A.projection.each s n (ZT.ofNat β) ⋏
  A.auxiliary.each s n (ZT.ofNat (N*T)) ⋏
  A.pairing.each s n (ZT.ofNat (two*β+P)) ⋏
  A.ramified.each s (num 5*m) (ZT.ofNat (N*T))

def arch (n m : PTm 1) :=
  ZT.ofNat two*(A.norm.archSum n+ZT.ofNat one*A.projection.archSum n+
    ZT.ofNat two*A.auxiliary.archSum n+ZT.ofNat one*A.pairing.archSum n+
    ZT.ofNat one*A.ramified.archSum (num 5*m))

def fees (n m : PTm 1) :=
  let a := combine (A.norm.feeSum n) (A.projection.feeSum n) one
  let b := combine a (A.auxiliary.feeSum n) two
  let c := combine b (A.pairing.feeSum n) one
  let d := combine c (A.ramified.feeSum (num 5*m)) one
  combine d d one

end InverseRows

def inversePrice (m N T k β Δ : PTm 1) :=
  ZT.ofNat (num 10*m*N*T)+ZT.ofNat k*(ZT.ofNat (num 6*β)-ZT.ofNat Δ)

private theorem inverse_arithmetic (n m N T k β J P Δ η : PTm 1)
    (even : Γ ⊢[PRAAx] k ≐ two*n)
    (gap : Γ ⊢[PRAAx] P+Δ ≐ J)
    (room : Γ ⊢[PRAAx] le (η+two*k*N*T) (two*k*β)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat n*(ZT.ofNat β-ZT.ofNat J)+
      ZT.ofNat one*(ZT.ofNat n*ZT.ofNat β)+ZT.ofNat two*(ZT.ofNat n*ZT.ofNat (N*T))+
      ZT.ofNat one*(ZT.ofNat n*ZT.ofNat (two*β+P))+
      ZT.ofNat one*(ZT.ofNat (num 5*m)*ZT.ofNat (N*T))))
      (inversePrice m N T k β Δ-ZT.ofNat η) := by
  unfold inversePrice
  ipra_zle sl room with (𝔞 (num 4*β+two*N*T)-𝔞 Δ)*natEq even - 𝔞 (two*n)*natEq gap

/-- Transfer the product of the five families to a single signed height.
The archimedean comparison and the finite majorant include the relation
of the ratios to the Hecke product, including any omitted Euler factors. -/
theorem inverse_of_rows {s : Scale} {M L : PTm 1} (hw : s.w = column M L)
    (A : InverseRows) (n m N T k β J P Δ η : PTm 1) {a : ZT 1} {R : ZB}
    (even : Γ ⊢[PRAAx] k ≐ two*n)
    (gap : Γ ⊢[PRAAx] P+Δ ≐ J)
    (room : Γ ⊢[PRAAx] le (η+two*k*N*T) (two*k*β))
    (rows : Γ ⊢[PRAAx] A.tests s n m N T β J P)
    (real : Γ ⊢[PRAAx] zle a (A.arch n m))
    (finite : Γ ⊢[PRAAx] primeMajorant R (A.fees n m) s.N) :
    Γ ⊢[PRAAx] bound s a R (inversePrice m N T k β Δ-ZT.ofNat η) := by
  unfold InverseRows.tests at rows
  ipra_rcases rows as ⟨norm,proj,aux,pair,ram⟩
  have first := product one (Family.sum norm) (Family.sum proj)
  have main := product one (product two first (Family.sum aux)) (Family.sum pair)
  exact of_primes hw (square (product one main (Family.sum ram))) real finite
    (inverse_arithmetic n m N T k β J P Δ η even gap room)

#print axioms inverse_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
