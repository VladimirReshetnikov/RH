import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOptimalScale
import IPRADerivations.Analysis.Polynomials.Products.RationalSignedWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBasisPlaces

/-! # Local scales from the actual matrices of the selected basis

Compute the filling cost and the two support costs separately. Both
sides use the inverse frame after the graph change. Before that change
the first right column pays for its own entries. Its spare allowance
is the largest valuation available to the volume multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalFullRankSolver (leftInverse)
open RationalLocalClearing (Readout)
open RationalMatrixValuation (optimalScale integral_optimalScale optimalScale_value)
open RationalPrimeValuation (nonzero value value_ratio)
open RationalPrimeValuationOrder (value_one zle_congr zle_refl)
open RationalWeightedLocal (product_value quotient_value weightLe_of_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (scalar)
open TerminalLatticeSample (templates)
open TerminalTraceGram (Data)

structure PacketExponents (n : ℕ) where
  response : ZT n
  group : ZT n
  extraResponse : ZT n
  extraGroup : ZT n

structure BasisExponents (n : ℕ) where
  left : PacketExponents n
  right : PacketExponents n

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x B : PTm n} {z : ZT n}

namespace PacketExponents

variable (v : PacketExponents n)

def weights (p f b : PTm n) : ThetaWeights n :=
  ⟨f, scalar p v.response, b, scalar p v.group,
    scalar p v.extraResponse, scalar p v.extraGroup⟩

def projected (f b : ZT n) := f + (v.group + (v.response + b))
def initial (f b : ZT n) := f + ((v.response + b) + v.group)
def auxiliary (f : ZT n) := f + ((v.extraResponse + ZT.ofNat zero) + v.extraGroup)

theorem auxiliary_value {f : PTm n} {s : ZT n} (b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] nonzero f ⋏ ZT.eq (value p f) s) :
    let w := (v.weights p f b).extra
    Γ ⊢[PRAAx] nonzero w ⋏ ZT.eq (value p w) (v.auxiliary s) :=
  product_value hp hf (product_value hp (product_value hp (value_ratio _ _ _ hp)
    (value_one _ hp)) (value_ratio _ _ _ hp))

theorem projected_value {f b : PTm n} {s t : ZT n} (c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] nonzero f ⋏ ZT.eq (value p f) s)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) t) :
    let w := multiply f ((v.weights p f c).projectedWeight b)
    Γ ⊢[PRAAx] nonzero w ⋏ ZT.eq (value p w) (v.projected s t) :=
  product_value hp hf (product_value hp (value_ratio _ _ _ hp)
    (product_value hp (value_ratio _ _ _ hp) hb))

theorem initial_value {f b : PTm n} {s t : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] nonzero f ⋏ ZT.eq (value p f) s)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) t) :
    let w := (v.weights p f b).selected
    Γ ⊢[PRAAx] nonzero w ⋏ ZT.eq (value p w) (v.initial s t) :=
  product_value hp hf (product_value hp (product_value hp (value_ratio _ _ _ hp) hb)
    (value_ratio _ _ _ hp))

end PacketExponents

namespace BasisExponents

variable (u : BasisExponents n) (a : Data 1)

def filling (a : Data 1) (p x : PTm n) :=
  optimalScale p (scalarAt a.filling x) (scalarAt a.rows x) (scalarAt a.coordinates x)

def first (a : Data 1) (p x B : PTm n) :=
  optimalScale p B (scalarAt a.support x) one

def inverse (a : Data 1) (t : Readout n) (p x : PTm n) :=
  let X := scalarAt a.support x
  optimalScale p (leftInverse t.F X X) X X

def initial (p x B : PTm n) :=
  u.right.initial (value p (filling a p x)) (value p (first a p x B))

def costs (p x B : PTm n) (z : ZT n) : ThetaCosts n :=
  let side (v : PacketExponents n) := v.weights p (filling a p x) (first a p x B)
  ⟨side u.left, side u.right, scalar p (z - u.initial a p x B)⟩

def budget (t : Readout n) (p x B : PTm n) (z : ZT n) :=
  let c := value p (filling a p x)
  let b := value p (inverse a t p x)
  zle (u.initial a p x B) z ⋏ zle (u.left.projected c b) z ⋏ zle (u.right.projected c b) z

def actions (L : PTm 1) (p x : PTm n) :=
  let side (v : PacketExponents n) (P : PTm 1) :=
    templates p (scalar p v.response) (scalar p v.group) (scalarAt L x) (scalarAt a.degree x)
      (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.group x) (scalarAt a.support x)
  side u.left a.conjugate ⋏ side u.right a.original

theorem basis_prices (L : PTm 1) (t : Readout n)
    (hp : Γ ⊢[PRAAx] prime p) (act : Γ ⊢[PRAAx] u.actions a L p x)
    (h : Γ ⊢[PRAAx] u.budget a t p x B z) :
    let b := inverse a t p x
    Γ ⊢[PRAAx] t.inverseBound p b (scalarAt a.support x) ⋏
      (u.costs a p x B z).basisPrices a L p (scalar p z) x B b := by
  intro b
  have hf : Γ ⊢[PRAAx] nonzero (filling a p x) := (optimalScale_value _ _ _ hp).andE₁
  have hb : Γ ⊢[PRAAx] nonzero b := (optimalScale_value _ _ _ hp).andE₁
  have hc : Γ ⊢[PRAAx] nonzero (first a p x B) := (optimalScale_value _ _ _ hp).andE₁
  have q : Γ ⊢[PRAAx] nonzero (scalar p z) ⋏ ZT.eq (value p (scalar p z)) z :=
    value_ratio _ _ _ hp
  have f : Γ ⊢[PRAAx] nonzero (filling a p x) ⋏
      ZT.eq (value p (filling a p x)) (value p (filling a p x)) :=
    .andI hf (ZT.derive rfl)
  refine .andI (integral_optimalScale _ _ _ hp) (.andI (integral_optimalScale _ _ _ hp)
    (.andI ?_ (.andI (.andI act.andE₁ ?_) (.andI act.andE₂ ?_))))
  · have a₀ := u.right.initial_value hp f (.andI hc (ZT.derive rfl))
    have v := quotient_value hp q (value_ratio p (z-u.initial a p x B).pos (z-u.initial a p x B).neg hp)
    refine weightLe_of_value hp a₀ v ?_
    change Γ ⊢[PRAAx] zle (u.initial a p x B) (z-(z-u.initial a p x B))
    exact zle_congr (ZT.derive rfl) (ZT.derive (by rw [ZT.toZ_sub,ZT.toZ_sub]; ring)) (zle_refl _)
  · exact weightLe_of_value hp (u.left.projected_value (first a p x B) hp f
      (.andI hb (ZT.derive rfl))) q h.andE₂.andE₁
  · exact weightLe_of_value hp (u.right.projected_value (first a p x B) hp f
      (.andI hb (ZT.derive rfl))) q h.andE₂.andE₂

#print axioms basis_prices

end BasisExponents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
