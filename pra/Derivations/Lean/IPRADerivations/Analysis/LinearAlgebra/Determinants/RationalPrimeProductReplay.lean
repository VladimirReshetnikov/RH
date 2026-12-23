import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeMatrixReplay
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeProductFloor

/-! # Valuations of matrix entries expanded as sums of weighted products

Every term may have its own product program, coefficient and signed
per-factor shortfall. A coefficient covering L copies of the shortfall
restores the full bound even for negative target valuations and zero
factors. The certificate uses rational equality throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalPrimeValuation (ratio)
open RationalPrimeValuationOrder (atLeast_mono atLeast_multiply product_floor)

variable {M : PRAModel} {x : M.V}

def weightedProduct (Ω : Set (Fm PTm 1)) (p L y : PTm 1) (k : ZT 1) : Prop :=
  ∃ (f : PTm 2) (z c : PTm 1) (w : ZT 1),
    rationalEq y (multiply c (product f L z)) ∈ Ω ∧
    atLeast p (ZT.ofNat L*w) c ∈ Ω ∧
    ∀ j : PTm 1, lt j L ∈ Ω → atLeast p (k-w) (inst2 f j z) ∈ Ω

theorem weighted_floor (gen : Generated M x) (p L y : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x)
    (term : weightedProduct (theory M x) p L y k) :
    atLeast p (ZT.ofNat L*k) y ∈ theory M x := by
  obtain ⟨f,z,c,w,eq,coeff,factors⟩ := term
  have rows := all_terms gen f p L z (k-w) factors
  ipra_derive [hp,eq,coeff,rows]
  have prod := product_floor f p L z (k-w) hp rows
  exact floor_of_equal p y _ _ hp eq
    (atLeast_mono (by ipra_zle 0) (atLeast_multiply hp coeff prod))

def productEntry (Ω : Set (Fm PTm 1)) (p L y : PTm 1) (k : ZT 1) : Prop :=
  let K := ZT.ofNat L*k
  ∃ (f : PTm 2) (N z : PTm 1),
    rationalEq y (multiply (ratio p K.neg K.pos) (RationalFiniteSum.sum f N z)) ∈ Ω ∧
    ∀ s : PTm 1, lt s N ∈ Ω → weightedProduct Ω p L (inst2 f s z) k

theorem replay_of_products (gen : Generated M x) (p L y : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x)
    (terms : productEntry (theory M x) p L y k) :
    entryReplay (theory M x) p y (ZT.ofNat L*k) := by
  obtain ⟨f,N,z,eq,rows⟩ := terms
  exact ⟨f,N,z,eq,fun s hs => weighted_floor gen p L _ k hp (rows s hs)⟩

#print axioms weighted_floor
#print axioms replay_of_products

end LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay
