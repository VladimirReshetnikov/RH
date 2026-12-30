import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPairedIndex
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedGramPrice

/-! # Independent constant changes for a pair of polynomial tables

The two changes may clear different short columns. Their determinant
orders add before multiplication by the degree of the monic algebra,
so only their sum enters the lower bound for the original norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMonicRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (determinant_transpose)
open RationalConstantMatrix (padded)
open RationalMonicAction (action)
open RationalMonicGram (element)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value ratio value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarRows (rows scalar ready shaped)
open RationalSquareComposition (same mul)
open RationalWeightedGramPrice (pair integral price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twoChanges (F m A B k d X Y : PTm n) :=
  let f := rows F m
  let op := fun C => action f (scalar F m (padded C k d) k d) m
  same (action f Y m) (mul (op B) (mul (op (transpose A k k)) (action f X m) m) m) m

theorem separate_value (p F m A B k d X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k))
    (hb : Γ ⊢[PRAAx] nonzero (determinant B k))
    (e : Γ ⊢[PRAAx] twoChanges F m A B k d X Y) :
    let x := norm (rows F m) X m
    let y := norm (rows F m) Y m
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y)
      (value p x + ZT.ofNat m * (value p (determinant A k) + value p (determinant B k))) := by
  intro x y
  let T := transpose A k k
  have tr := congr_value p _ _ hp ha (determinant_transpose A k)
  have left := index_value p F m T k d hp hm tr.andE₁
  have right := index_value p F m B k d hp hm hb
  have inner := value_multiply p _ _ hp left.andE₁ hn
  have outer := value_multiply p _ _ hp right.andE₁ inner.andE₁
  have eq := norm_change (rows F m) (scalar F m (padded T k d) k d)
    (scalar F m (padded B k d) k d) X Y m hm (shaped _ _)
    (ready _ _ _ _ _ hm).andE₂.andE₂ (ready _ _ _ _ _ hm).andE₂.andE₂ hx hy e
  have v := congr_value p y _ hp outer.andE₁ eq
  refine .andI v.andE₁ ?_
  ipra_lc [x,y,T] ZT.toZ_eq v.andE₂ + ZT.toZ_eq outer.andE₂ + ZT.toZ_eq inner.andE₂ +
    ZT.toZ_eq left.andE₂ + ZT.toZ_eq right.andE₂ + 𝔞 m * ZT.toZ_eq tr.andE₂

theorem separate_floor {p F m A B k d a b P Q h l D X : PTm n} (t : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le k l)
    (shape : Γ ⊢[PRAAx] rowShape X m zero) (nz : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k) ⋏ ZT.eq (value p (determinant A k)) (ZT.ofNat a))
    (hb : Γ ⊢[PRAAx] nonzero (determinant B k) ⋏ ZT.eq (value p (determinant B k)) (ZT.ofNat b))
    (cols : Γ ⊢[PRAAx] pair p (ratio p (-t).pos (-t).neg) k F m P Q h l D)
    (eq : Γ ⊢[PRAAx] twoChanges F m A B k d X (element F m P Q h l D)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat m * (ZT.ofNat (two*k)*t - ZT.ofNat (a+b)))
      (value p (norm (rows F m) X m)) := by
  let Y := element F m P Q h l D
  have hy := (ready F m (RationalPolynomialGram.gram P Q D h l) l (D+D) hm).andE₂.andE₂
  have det := separate_value p F m A B k d X Y hp hm shape hy nz ha.andE₁ hb.andE₁ eq
  have y := price p m (k+k) (norm (rows F m) Y m) (-t) hp det.andE₁
    (integral _ _ _ _ _ _ _ _ _ _ hp hm hk cols)
  ipra_zle zsl y with -ZT.toZ_eq det.andE₂ - 𝔞 m * ZT.toZ_eq ha.andE₂ - 𝔞 m * ZT.toZ_eq hb.andE₂

#print axioms separate_value
#print axioms separate_floor

end LeanProofs.IPRA.Analysis.RationalMonicRepresentation
