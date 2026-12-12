import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexReciprocal

/-! Rational scalar dilation of local coordinates. Dividing an integral
matrix by a common scalar leaves exactly that scalar as a multiplier.
Dilation can pass through arbitrary intervening linear maps. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open Primes (prime)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply scalarOne subst_embed)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (same sameRow lift mul assoc trans symm compose refl subst_lift subst_mul)
open TerminalWeightedScalar (matrix row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dilateBody : PTm 3 := multiply (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))
def dilate (c U m : PTm n) := table dilateBody m m (pairT c U)
def scaleMatrix (c m : PTm n) := diagonal (embed c) m m

ipra_subst dilate
ipra_subst scaleMatrix [subst_diagonal,subst_embed]

theorem dilate_entry (c U m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (dilate c U m) i j ≐ multiply c (cell U i j) := by
  refine (table_lookup dilateBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [dilateBody]

theorem dilate_weight (p c d U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne)
    (h : Γ ⊢[PRAAx] integralMatrix p U m) :
    Γ ⊢[PRAAx] matrix p c (dilate d U m) m := by
  unfold matrix row
  ipra_enter [hi,hj] with [hp,inv,h] using [Fermat.subst_prime,subst_multiply,
    subst_integralMatrix,subst_dilate,RationalGaussianEmbedding.subst_scalarOne]
  ipra_scope [i,j] sh Δ shifting [c,d,U,m]
  have e := (multiply_congr (.eqRefl c') (dilate_entry d' U' m' i j hi hj)).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr inv (.eqRefl _)))
  exact TerminalLocalCoefficient.transfer _ e
    (TerminalWeightedLocal.ordinary _ _ hp (TerminalIndexedLattice.at_cell _ _ _ _ _ h hi hj))

theorem dilate_lift (c U m : PTm n) :
    Γ ⊢[PRAAx] same (lift (dilate c U m) m) (mul (scaleMatrix c m) (lift U m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_dilate,subst_lift,subst_mul,subst_scaleMatrix]
  ipra_scope [i,j] sh Δ shifting [c,U,m]
  have a := (matrix_lookup U' m' m' i j hi hj).eqSymm
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (dilate_entry _ _ _ _ _ hi hj)).eqTrans ?_)
  exact (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) a).eqTrans
    (TerminalIndexedScale.left (embed c') (lift U' m') m' i j hi hj).eqSymm)

theorem commute_scale (A c X m : PTm n) :
    Γ ⊢[PRAAx] same (mul A (mul (scaleMatrix c m) X m) m)
      (mul (scaleMatrix c m) (mul A X m) m) m := by
  let D := scaleMatrix c m
  have a := symm (assoc (Γ := Γ) A D X m)
  have b := compose (symm (TerminalIndexedScale.commute (Γ := Γ) (embed c) A m)) (refl X m)
  have d := assoc (Γ := Γ) D A X m
  exact trans (trans a b) d

theorem scaled_coordinates (B c T m : PTm n) :
    Γ ⊢[PRAAx] same (mul (lift B m) (lift (dilate c T m) m) m)
      (mul (scaleMatrix c m) (mul (lift B m) (lift T m) m) m) m := by
  have a := compose (refl (lift B m) m) (dilate_lift (Γ := Γ) c T m)
  exact trans a (commute_scale (lift B m) c (lift T m) m)

#print axioms dilate_weight
#print axioms scaled_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
