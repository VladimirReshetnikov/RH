import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplier
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionRatio

/-! # The two test pairings in an inverse Gram ratio

Each side may use its own multiplier. Both sides see the same
reference value, and each receives half of the local correction. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open RationalArithmetic (multiply subst_multiply)
open RationalMetricPairing (pairing)
open RationalPrimeValuation (value nonzero value_multiply value_power)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open GRH.TerminalGainWeight (column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfTest (p S c e a u d : PTm n) :=
  nonzero d ⋏ nonzero a ⋏
    zle (ZT.ofNat (two*S)*(value p a-value p u-ZT.ofNat c*value p d)) (ZT.ofNat (c*e))

def pairTests (A : Projection n) (p S c e u d g : PTm n) :=
  nonzero u ⋏
    halfTest p S c e (determinant (pairing A.H A.X A.V A.b A.k) A.k) u d ⋏
    halfTest p S c e (determinant (pairing A.H A.V A.Y A.b A.k) A.k) u g

theorem pair_residual {A : Projection n} {p S c e u d g : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] A.pairTests p S c e u d g) :
    Γ ⊢[PRAAx] zle (ZT.ofNat S*(-value p (A.residual u) -
      ZT.ofNat c*value p (multiply d g))) (ZT.ofNat (c*e)) := by
  have x := h.andE₂.andE₁
  have y := h.andE₂.andE₂
  have prod := value_multiply _ _ _ hp x.andE₁ y.andE₁
  have cross : Γ ⊢[PRAAx] nonzero A.cross ⋏ ZT.eq (value p A.cross)
      (value p (determinant (pairing A.H A.X A.V A.b A.k) A.k)+
       value p (determinant (pairing A.H A.V A.Y A.b A.k) A.k)) :=
    value_multiply _ _ _ hp x.andE₂.andE₁ y.andE₂.andE₁
  have sq := value_power p u two hp h.andE₁
  have ratio := value_divide _ _ _ hp sq.andE₁ cross.andE₁
  apply PolynomialBisection.zle_scale_cancel (c := two) Common.one_le_two
  unfold residual
  ipra_zle zsl x.andE₂.andE₂ + zsl y.andE₂.andE₂ with
    𝔞 (two*S)*(ZT.toZ_eq ratio.andE₂ + ZT.toZ_eq sq.andE₂ - ZT.toZ_eq cross.andE₂ +
      𝔞 c*ZT.toZ_eq prod.andE₂)

def pairedTests (s : Scale) (A : Projection 2) (u f : PTm 2) (d g S : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
    let i := fstT (var 1)
    let x := pairT (var 0) (sndT (var 1))
    (A.atEntry i x).pairTests (var 0) (Syn.shift S) (Syn.shift s.c)
      (inst2 f (var 0) (var 1)) (inst2 u i x) (Syn.shift d) (Syn.shift g))

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L S E T m β d g : PTm 1}
  {ζ : ZT 1} {A : Projection 2} {u f : PTm 2}

theorem multiplied_residual (h : Δ ⊢[PRAAx] pairedTests s A u f d g S) :
    Δ ⊢[PRAAx] multiplied s (A.residual u) f (multiply d g) S := by
  unfold multiplied
  ipra_enter [hi,hp]
  rw [residual_at]
  exact pair_residual hp ((h.allOpen.wk.wk.impE hi).impE hp)

theorem residual_price (hw : s.w = column M L) (hf : s.F = fact L)
    (hu : s.U = S*E)
    (ht : Δ ⊢[PRAAx] le one (s.U*s.F)) (hm : Δ ⊢[PRAAx] le one M)
    (hl : Δ ⊢[PRAAx] le (M*s.N) L)
    (units : Δ ⊢[PRAAx] ap2 (sumF (f*s.w)) s.N (var 0) ≐ T)
    (price : indexed Δ m ⊢[PRAAx] multiplierPrice s.index (multiply d g)
      (atIndex M) (atIndex (two*β)) ζ)
    (tests : indexed Δ m ⊢[PRAAx] pairedTests s.index A u (sndB f) d g (atIndex S)) :
    Δ ⊢[PRAAx] (finiteValues (A.residual u)).each s m (ZT.ofNat (two*β+E*T)) :=
  multiplied_family hw hf hu ht hm hl units price (multiplied_residual tests)

#print axioms pair_residual
#print axioms multiplied_residual
#print axioms residual_price

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
