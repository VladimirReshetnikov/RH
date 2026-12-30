import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSliceTransport
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPairedIndex
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedGramPrice
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedMixedColumns

/-! # Signed order in the norm of a pair of polynomial tables

Use one local change of basis for both sets of short columns.
The coefficient maps can be different on each side. The paired
determinant then receives twice the row lattice order, multiplied
by the degree of the monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26100

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalFullRankSolver (fullColumns)
open RationalGraphColumns (sliceMaps weighted_local_inverse)
open RationalIntegralColumns (auxiliary)
open RationalLocalLattice (rowLatticeVal)
open RationalMixedColumns (mixed mixed_columns)
open RationalMonicGram (element)
open RationalMonicRepresentation (paired_value twoSided)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (ratio value nonzero)
open RationalScalarRows (rows ready)
open RationalWeightedGramPrice (pair integral price)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W L k m F h l D : PTm n}

theorem weighted_mixed {A B X Y U V q d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns W L k)
    (hk : Γ ⊢[PRAAx] le k l) (hw : Γ ⊢[PRAAx] D ≐ d+d)
    (field : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (left : Γ ⊢[PRAAx] sliceMaps p q A U W h L k d)
    (right : Γ ⊢[PRAAx] sliceMaps p q B V W h L k d)
    (auxL : Γ ⊢[PRAAx] auxiliary p A X h k l d)
    (auxR : Γ ⊢[PRAAx] auxiliary p B Y h k l d) :
    let T := localInverse p W L k
    Γ ⊢[PRAAx] pair p q k F m (mixed A T X h k l d) (mixed B T Y h k l d) h l D := by
  intro T
  refine .andI field ?_
  ipra_rw [hw] using [RationalWeightedGram.subst_columns]
  exact .andI (mixed_columns hp hk (weighted_local_inverse hp left rank) auxL)
    (mixed_columns hp hk (weighted_local_inverse hp right rank) auxR)

theorem paired_floor {P Q X d : PTm n} (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns W L k)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le k l)
    (shape : Γ ⊢[PRAAx] rowShape X m zero) (nz : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (cols : Γ ⊢[PRAAx] pair p (ratio p (-w).pos (-w).neg) k F m P Q h l D)
    (eq : Γ ⊢[PRAAx] twoSided F m (localInverse p W L k) k d X (element F m P Q h l D)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*m) * (ZT.ofNat k*w + rowLatticeVal p W L k))
      (value p (norm (rows F m) X m)) := by
  let T := localInverse p W L k
  let Y := element F m P Q h l D
  have inv := (inverse_spec hp rank).andE₂
  have hy := (ready F m (RationalPolynomialGram.gram P Q D h l) l (D+D) hm).andE₂.andE₂
  have det := paired_value p F m T k d X Y hp hm shape hy nz inv.andE₁ eq
  have y := price p m (k+k) (norm (rows F m) Y m) (-w) hp det.andE₁
    (integral _ _ _ _ _ _ _ _ _ _ hp hm hk cols)
  ipra_zle [T] zsl y with -ZT.toZ_eq det.andE₂ - 𝔞 (two*m) * ZT.toZ_eq inv.andE₂

#print axioms weighted_mixed
#print axioms paired_floor

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
