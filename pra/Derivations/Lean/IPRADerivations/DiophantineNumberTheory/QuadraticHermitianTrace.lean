import IPRADerivations.Algebra.QuadraticPrincipalImage
import IPRADerivations.Algebra.QuadraticPrimitive
import IPRADerivations.DiophantineNumberTheory.QuadraticTracePairing

/-! # A Hermitian trace with the inverse different

In the basis 1, β with β² = β − t, put δ = 2β − 1.
For d = 4t − 1 the trace of βδz is −d times the sum of the
coordinates of z. Contracting against a symmetric integer matrix
identifies this sum with the numerator of the trace pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (pairDot)
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace)
open LeanProofs.IPRA.ZB (action actionArgs dot_action symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generator : QT n := ⟨ZT.ofNat zero, ZT.ofNat one⟩
def radical : QT n := ⟨-ZT.ofNat one, ZT.ofNat two⟩

def weightedTrace (t : PTm n) (z : QT n) :=
  let mul := QT.mul (-ZT.ofNat t) (ZT.ofNat one)
  trace (ZT.ofNat one) (mul (mul generator radical) z)

theorem radical_square (t d : PTm n) (h : Γ ⊢[PRAAx] two*two*t ≐ d+one) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul (-ZT.ofNat t) (ZT.ofNat one) radical radical)
      ⟨-ZT.ofNat d, ZT.ofNat zero⟩ := by
  refine .andI ?_ ?_
  · ipra_lc [QT.mul,radical,two] -natEq h
  · ipra_lc [QT.mul,radical,two]

theorem weighted_value (t d : PTm n) (z : QT n) (h : Γ ⊢[PRAAx] two*two*t ≐ d+one) :
    Γ ⊢[PRAAx] ZT.eq (weightedTrace t z) (-(ZT.ofNat d * (z.re+z.im))) := by
  ipra_lc [weightedTrace,trace,QT.mul,generator,radical,two] -ZT.toZ Γ (z.re+z.im) * natEq h

/-- The product x* R y. The two columns of real and imaginary parts
of R y index the dot products. -/
def hermitian (R a b : ZB) (N p t x y : PTm n) :=
  let col := fun f => QT.conj (ZT.ofNat one) (pairDot a b (action R f) N x (actionArgs N p y))
  QT.add (col a) (QT.mul (-ZT.ofNat t) (ZT.ofNat one) generator (col b))

theorem hermitian_coordinates (R a b : ZB) (N p t x y : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric R N p) :
    let z := hermitian R a b N p t x y
    Γ ⊢[PRAAx] ZT.eq (z.re + z.im) (numerator R a b N p t x y) := by
  intro z
  ipra_zlc [z,hermitian,QT.add,QT.conj,QT.mul,generator,pairDot,numerator]
    dot_action R a a N p x y hs + dot_action R a b N p x y hs

theorem hermitian_trace (R a b : ZB) (N p t d x y : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric R N p) (h : Γ ⊢[PRAAx] two*two*t ≐ d+one) :
    Γ ⊢[PRAAx] ZT.eq (weightedTrace t (hermitian R a b N p t x y))
      (-(ZT.ofNat d * numerator R a b N p t x y)) := by
  ipra_zlc weighted_value t d (hermitian R a b N p t x y) h -
    𝔞 d * hermitian_coordinates R a b N p t x y hs

#print axioms radical_square
#print axioms weighted_value
#print axioms hermitian_coordinates
#print axioms hermitian_trace

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
