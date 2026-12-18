import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicEvaluation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantRatios
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChainNorm
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAuxiliaryNorm

/-! # From cyclic evaluation differences to the two scalar comparisons

At each prime the test for each slot can choose either of the two
orders. The resulting denominator is independent of the prime and
slot. This applies before taking the square root in a chain as well
as to the square of an auxiliary scalar.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ChainRatios

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero signedPower value)
open RationalProductValues (regular capped pairedOrder subst_pairedOrder paired_positive)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power)
open Valuation (val)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {q p m n S N : PTm 1} {a b C Q : PTm 2} {l : ZT 2} {R : ZB} {X Y : Fiber}
  (d : ChainRatios) (e : Evaluation) (U k : PTm 2)

def observations (q p n : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift (Syn.shift n)) ⟶ e.observed U k (var 1)
    (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift p)) one (var 0) (var 2)
    (value (var 1) (inst2 d.g (var 0) (Syn.shift d.y)) -
      value (var 1) (inst2 d.f (var 0) (Syn.shift d.x))))

theorem capped_of_observations (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p))
    (h : Δ ⊢[PRAAx] d.observations e U k q p n) :
    Δ ⊢[PRAAx] capped d.f d.g (var 0) (val (var 0) (Syn.shift (pairedOrder q p (num 4))))
      (Syn.shift n) d.x d.y := by
  unfold capped
  ipra_enter [hi] with [hl,hq,hp] using [subst_prime,subst_pairedOrder,val,subst_ap2,subst_pairT]
  have data := h.allOpen.wk.impE hi
  exact e.discrete hl hq hp (e.reads_of_observed U k hl hq hp data)

theorem costs_of_observations (K J S : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p))
    (hf : Δ ⊢[PRAAx] regular d.f (Syn.shift n) d.x)
    (hg : Δ ⊢[PRAAx] regular d.g (Syn.shift n) d.y)
    (h : Δ ⊢[PRAAx] d.observations e U k q p n) :
    Δ ⊢[PRAAx] (d.fixed (pairedOrder q p (num 4))).costs (constantFamily K J) n S := by
  have pos : Δ ⊢[PRAAx] le one (Syn.shift (pairedOrder q p (num 4))) := by
    simp only [Syn.shift,subst_pairedOrder,PTm.subst_num]
    exact paired_positive (num 4) hq hp
  exact d.fixed_costs K J S hl pos hf hg (le_refl _)
    (d.capped_of_observations e U k hl hq hp h)

def evaluationNorms (q p n : PTm 1) (a b C Q : PTm 2) (l : ZT 2) :=
  let r := Syn.shift n
  nonzero C ⋏ le one Q ⋏ neg (dvd (var 0) Q) ⋏ regular d.f r d.x ⋏ regular d.g r d.y ⋏
    rationalEq a (multiply C (power (scalarProduct d.f r d.x) two)) ⋏
    rationalEq b (multiply (multiply C (signedPower (natCode Q) l))
      (power (scalarProduct d.g r d.y) two)) ⋏
    d.observations e U k q p n

theorem norms_of_evaluations (K J S : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p))
    (h : Δ ⊢[PRAAx] d.evaluationNorms e U k q p n (power (X.chain m).c two)
      (power (Y.chain m).c two) C Q l) :
    Δ ⊢[PRAAx] (d.fixed (pairedOrder q p (num 4))).norms X Y (constantFamily K J) C Q l m n S := by
  dsimp only [evaluationNorms] at h
  ipra_rcases h as ⟨hc,hQ,away,hf,hg,eqf,eqg,h⟩
  exact .andI hc (.andI hQ (.andI away (.andI hf (.andI hg (.andI eqf (.andI eqg
    (d.costs_of_observations e U k K J S hl hq hp hf hg h)))))))

def auxiliaryEvaluations (q p : PTm 1) (R : ZB) (a b C Q : PTm 2) (l : ZT 2) (n S N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    d.evaluationNorms e U k q p n a b C Q l ⋏
    zle (R.val (var 0) (var 1)) (-(ZT.ofNat (Syn.shift S)*value (var 0) (divide a b))))

theorem auxiliary_of_evaluations (K J : PTm 1)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] d.auxiliaryEvaluations e U k q p R a b C Q l n S N) :
    Γ ⊢[PRAAx] ((d.fixed (pairedOrder q p (num 4))).auxiliary n).tests (constantFamily K J) R n S N := by
  apply tests_of_norms _ (a := a) (b := b) (C := C) (Q := Q) (l := l)
  dsimp only [auxiliaryNorms]
  ipra_enter [hi,hl] with [hq,hp]
  have data := (h.allOpen.wk.wk.impE hi).impE hl
  have facts := data.andE₁
  dsimp only [evaluationNorms] at facts
  ipra_rcases facts as ⟨hc,hQ,away,hf,hg,eqf,eqg,obs⟩
  exact .andI hc (.andI hQ (.andI away (.andI hf (.andI hg (.andI eqf (.andI eqg
    (.andI data.andE₂ (d.costs_of_observations e U k K J S hl hq hp hf hg obs))))))))

#print axioms capped_of_observations
#print axioms costs_of_observations
#print axioms norms_of_evaluations
#print axioms auxiliary_of_evaluations

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ChainRatios
