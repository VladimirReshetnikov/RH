import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphRatio

/-! # Two-sided constant changes in a monic algebra

Transposing the first factor leaves the determinant unchanged. A
graph clearing matrix on both sides thus costs twice its index,
multiplied by the degree of the algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMonicRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (determinant_transpose)
open RationalConstantMatrix (padded)
open RationalGraphColumns (S divisor graph_bound)
open RationalMonicAction (action)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarRows (rows scalar ready shaped)
open RationalSquareComposition (same mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twoSided (F m A k d X Y : PTm n) :=
  let f := rows F m
  let op := fun B => action f (scalar F m (padded B k d) k d) m
  same (action f Y m) (mul (op A) (mul (op (transpose A k k)) (action f X m) m) m) m

theorem paired_value (p F m A k d X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k))
    (e : Γ ⊢[PRAAx] twoSided F m A k d X Y) :
    let x := norm (rows F m) X m
    let y := norm (rows F m) Y m
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y)
      (value p x + ZT.ofNat (two*m)*value p (determinant A k)) := by
  intro x y
  let B := transpose A k k
  have t := congr_value p _ _ hp ha (determinant_transpose A k)
  have a := index_value p F m A k d hp hm ha
  have b := index_value p F m B k d hp hm t.andE₁
  have pair := value_multiply p _ _ hp b.andE₁ hn
  have prod := value_multiply p _ _ hp a.andE₁ pair.andE₁
  have eq := norm_change (rows F m) (scalar F m (padded B k d) k d)
    (scalar F m (padded A k d) k d) X Y m hm (shaped _ _)
    (ready _ _ _ _ _ hm).andE₂.andE₂ (ready _ _ _ _ _ hm).andE₂.andE₂ hx hy e
  have v := congr_value p y _ hp prod.andE₁ eq
  refine .andI v.andE₁ (ZT.derive ?_)
  dsimp only [B,x,y] at *
  simp only [ZT.toZ_eq v.andE₂,ZT.toZ_eq prod.andE₂,ZT.toZ_eq pair.andE₂,ZT.toZ_eq a.andE₂,
    ZT.toZ_eq b.andE₂,ZT.toZ_eq t.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,two,one,
    Q.mk_mul,Q.mk_succ,Q.mk_zero,map_mul,map_add,map_one,map_zero]
  ring

theorem graph_cost (p F m W L k d X Y c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c)
    (e : Γ ⊢[PRAAx] twoSided F m (S W L k) k d X Y) :
    let x := norm (rows F m) X m
    let y := norm (rows F m) Y m
    Γ ⊢[PRAAx] nonzero y ⋏ zle (value p y) (value p x + ZT.ofNat (m*(two*c))) := by
  intro x y
  ipra_rcases RationalGraphColumns.spec (Γ := Γ) W L k as ⟨_,_,_,_,_,nz⟩
  have eq := paired_value p F m _ k d X Y hp hm hx hy hn nz e
  have bound := graph_bound W L k c hp price
  refine .andI eq.andE₁ ?_
  ipra_zle 𝔞 (two*m)*zsl bound with -ZT.toZ_eq eq.andE₂

#print axioms paired_value
#print axioms graph_cost

end LeanProofs.IPRA.Analysis.RationalMonicRepresentation
