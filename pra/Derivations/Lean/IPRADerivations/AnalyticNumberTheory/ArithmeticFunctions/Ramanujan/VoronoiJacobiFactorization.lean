import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiJacobiProjector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiImageCriterion

/-! # A principal factorization for the selected product

Let U be the product of all selected place operators. The Jacobi
matrix J and its companion C satisfy JC = qI. Here we identify the
two sides of this factorization modulo q by showing that J(I − U)
and CU both vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open Primes (prime)
open ModularArithmetic.Jacobi
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockRank (regular_comm)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integral_of_integer)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt rowsDivisible separate_rows)
open RationalResidueProjector (orthogonal complement subst_complement complement_regular)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg subst_isRatAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T m H R E e j v : PTm n}

theorem selectors_test (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (rows : Γ ⊢[PRAAx] splitRows q h M T m H) :
    Γ ⊢[PRAAx] imageTest q h M j v H (selectors q h M j v T m M) m m := by
  unfold imageTest
  ipra_enter [hu] with [hq,hh,level,alg,reg,ht] using [Fermat.subst_prime,subst_isRatAlg,
    subst_inRegAlg,subst_integerRect,subst_imageRow,subst_selectors,subst_nextRow]
  exact selectors_image_row _ _ hq hh level hu alg reg ht (rows.allOpen.wk.impE hu)

theorem complement_test {B : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (inv : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m)
    (ib : Γ ⊢[PRAAx] integerRect B m m) (test : Γ ⊢[PRAAx] imageTest q h M j v H B m m) :
    Γ ⊢[PRAAx] orthogonal q (complement (selectors q h M j v T m M) m) B m := by
  unfold orthogonal
  refine separate_rows hq ir inv ?_
  unfold rowsDivisible
  ipra_enter [hu] with [hq,hh,level,alg,reg,ht,ib] using [Fermat.subst_prime,subst_isRatAlg,
    subst_inRegAlg,subst_integerRect,subst_peDivRect,subst_matMul,subst_nextRow,subst_complement,
    subst_selectors]
  exact complement_image_row hq hh level hu alg reg ht (rows.allOpen.wk.impE hu) ib
    (test.allOpen.wk.impE hu)

theorem jacobi_factorization (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (unit : Γ ⊢[PRAAx] gcd v M ≐ one) (hj : Γ ⊢[PRAAx] neg (dvd M j))
    (next : Γ ⊢[PRAAx] neg (dvd M (succ j))) (field : Γ ⊢[PRAAx] isRatField E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (live : Γ ⊢[PRAAx] neg (peDivRect q one (nextRow H one m) one m))
    (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (inv : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m) :
    let U := selectors q h M j v T m M
    let J := jacobiMatrix q j v T m
    let C := companionMatrix q j v T m
    Γ ⊢[PRAAx] matEq (matMul J C m m m) (scaleMat (natCode q) (identityMat m) m m) m m ⋏
      orthogonal q J (complement U m) m ⋏ orthogonal q C U m := by
  intro U J C
  have alg := field.andE₁.andE₁
  have prod := product_of_rows hq hh level hm unit hj next field reg ht period rows live
  have us := selectors_closed q h M j v M alg reg ht
  have mats := matrix_integers q j v ht
  have it := integral_of_integer hq ht
  refine .andI prod (.andI ?_ ?_)
  · have test := image_test hq hh level hm unit hj it rows
      (integral_of_integer hq (integer_identity m)) (matMul_id_right J m m)
    have jr : Γ ⊢[PRAAx] inRegAlg E e m J :=
      ModularArithmetic.TeichmullerWeights.sum_regular _ _ _ _ _ alg reg
    exact peDivRect_congr_matEq hq (regular_comm field.andE₁ jr (complement_regular alg us.andE₂))
      (complement_test hq hh level alg reg ht rows ir inv mats.andE₁ test)
  · have test := selectors_test j v hq hh level alg reg ht rows
    have sol := image_solve hq hh level hm unit hj it rows ir inv
      mats.andE₂ us.andE₁ prod test
    exact integral_of_integer hq sol.andE₁

#print axioms selectors_test
#print axioms complement_test
#print axioms jacobi_factorization

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
