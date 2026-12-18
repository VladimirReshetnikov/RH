import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaleShift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredGramFloor
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalComparison
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalCapProduct

/-! # A product lower bound for paired diagonal charges

For a full column matrix B, read the measured matrix R B through J.
The denominator of J is charged on each column of each of the two
packets. The Gram determinant cancels any possible gain from this
coordinate choice, up to the square of the graph divisor of R B.
The horizon only has to cover J, independently of B and R.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArithmetic (multiply subst_multiply)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalGraphColumns (divisor)
open RationalLocalClearing (gram_nonzero reader_gram_floor clearCost indexQuotient
  index_dvd index_value)
open RationalMatrixAlgebra
open RationalMatrixValuation (optimalScale optimalScale_nonpositive)
open RationalPositiveCover (top bottom)
open RationalPrimeValuation (value value_multiply prescribed_nonzero
  absCross supportBound subst_supportBound absoluteCap cap_of_product_dvd)
open RationalPrimeValuationOrder (zle_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m L r B R J x N U V : PTm n}

private theorem inside {q b j z g v : ZT n} {e : PTm n}
    (floor : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (q + ZT.ofNat two * (ZT.ofNat r * b + ZT.ofNat e)))
    (test : Γ ⊢[PRAAx] zle b j)
    (low : Γ ⊢[PRAAx] ZT.eq g (ZT.ofNat r * (-z + -z)))
    (hi : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat r * ((j-z) + (j-z)))) :
    Γ ⊢[PRAAx] zle (g - ZT.ofNat two * ZT.ofNat e) (q + v) := by
  ipra_zle [two] zsl floor + 𝔞 r * (zsl test + zsl test) with ZT.toZ_eq hi - ZT.toZ_eq low

variable (j z : ZT 2)

private theorem reader_product_at (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (rank : Γ ⊢[PRAAx] fullColumns B m r)
    (big : Γ ⊢[PRAAx] le (supportBound J) N)
    (test : Γ ⊢[PRAAx] lt p N ⟶
      zle (value p (optimalScale p J m L)) (j.subst ![p,x])) :
    let q := determinant (matMul (transpose B m r) B r m r) r
    let e := clearCost p (matMul R B L m r) L r
    let v := pairedAmount (j-z) (j-z) x N r
    Γ ⊢[PRAAx] zle (value p (pairedAmount (-z) (-z) x N r) - ZT.ofNat two * ZT.ofNat e)
      (value p (multiply q v)) := by
  intro q e v
  have hi := value_multiply p q v hp (gram_nonzero rank)
    (amount_nonzero r (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _))
  refine zle_congr (ZT.derive rfl) hi.andE₂.eqSymm ?_
  have floor := reader_gram_floor hp inv rank
  dsimp only [q,e,v,pairedAmount] at floor ⊢
  ipra_cases lt_or_le p N as [early,late] with [hp,floor,test,big]
  · have g := amount_prescribed (-z) (-z) x N r hp early
    have v := amount_prescribed (j-z) (j-z) x N r hp early
    simp only [ZT.subst_neg,ZT.subst_sub] at g v
    exact inside floor (test.impE early) g v
  · have g := amount_outside (-z) (-z) x N r hp late
    have v := amount_outside (j-z) (j-z) x N r hp late
    have h := optimalScale_nonpositive m L hp (le_trans big late)
    ipra_zle zsl floor + 𝔞 two * (𝔞 r * zsl h) with ZT.toZ_eq v - ZT.toZ_eq g

theorem reader_product_dvd (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (rank : Γ ⊢[PRAAx] fullColumns B m r)
    (big : Γ ⊢[PRAAx] le (supportBound J) N)
    (test : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      zle (value (var 0) (optimalScale (var 0) (Syn.shift J) (Syn.shift m) (Syn.shift L)))
        (j.subst ![var 0,Syn.shift x]))) :
    let q := determinant (matMul (transpose B m r) B r m r) r
    let d := divisor (matMul R B L m r) L r
    let a := indexQuotient (pairedAmount (-z) (-z) x N r) d
    let b := multiply q (pairedAmount (j-z) (j-z) x N r)
    Γ ⊢[PRAAx] dvd (absCross a b) (absCross b a) := by
  intro q d a b
  have hz := amount_nonzero r (prescribed_nonzero (Γ := Γ) (-z) x N) (prescribed_nonzero (-z) x N)
  have hi := value_multiply _ q (pairedAmount (j-z) (j-z) x N r) prime_two (gram_nonzero rank)
    (amount_nonzero r (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _))
  refine index_dvd (X := matMul R B L m r) (L := L) (r := r) (v := pairedAmount (-z) (-z) x N r)
    hz hi.andE₁ ?_
  ipra_enter [hp] with [inv,rank,big] using [b,q,subst_matEq,subst_matMul,subst_identityMat,
    subst_fullColumns,subst_supportBound,subst_multiply,subst_determinant,
    subst_transpose,subst_pairedAmount]
  exact reader_product_at j z hp inv rank big (test.allOpen.wk.impE hp)

theorem reader_cap (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (rank : Γ ⊢[PRAAx] fullColumns B m r)
    (big : Γ ⊢[PRAAx] le (supportBound J) N)
    (test : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      zle (value (var 0) (optimalScale (var 0) (Syn.shift J) (Syn.shift m) (Syn.shift L)))
        (j.subst ![var 0,Syn.shift x]))) :
    let q := determinant (matMul (transpose B m r) B r m r) r
    let d := divisor (matMul R B L m r) L r
    (Γ ⊢[PRAAx] absoluteCap (top q) (bottom q) (pairedAmount (j-z) (j-z) x N r) U V) →
      (Γ ⊢[PRAAx] absoluteCap one one (indexQuotient (pairedAmount (-z) (-z) x N r) d) U V) := by
  intro q d h
  have hz := amount_nonzero r (prescribed_nonzero (Γ := Γ) (-z) x N) (prescribed_nonzero (-z) x N)
  exact cap_of_product_dvd (gram_nonzero rank)
    (amount_nonzero r (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _))
    (index_value (matMul R B L m r) L r prime_two hz).andE₁
    (reader_product_dvd j z inv rank big test) h

#print axioms reader_product_dvd
#print axioms reader_cap

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
