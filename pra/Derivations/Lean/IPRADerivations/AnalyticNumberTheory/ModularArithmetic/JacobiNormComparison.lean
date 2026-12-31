import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReadRowFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiTensorLookup
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleLiftProduct

/-! # Multiplication modulo the conjugate-factor row condition

Compare the product of two isometries with the isometry assigned
to the product tuple. Every unit label and coordinate row gives
the same action. The inverse of the square table removes those
tests and leaves just the repeated conjugate factor. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open ColumnFrames (projectors subst_projectors tupleLift subst_tupleLift tuple_read_at
  coded_product same_coded_action)
open RationalDoubleCoset (traceBasis subst_traceBasis)
open RationalKroneckerProduct (matKron)
open RationalLevelPrefix (subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt)
open RationalSplitColumn (readRowTests modAt_of_readRows readRow_factor_at subst_readRow)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p h M T f H X E a C r R m s Q t u v B D V N : PTm n}

def tensorInverse (p h M T f H X r : PTm n) :=
  matKron (lookupInverse p h M T X f H) (identityMat r) f f r r

def lookupData (p M f H r R : PTm n) :=
  le f (phi M) ⋏ integralRect p R (f*r) (f*r) ⋏
    matEq (matMul R (tensorLookup M f H r) (f*r) (f*r) (f*r)) (identityMat (f*r)) (f*r) (f*r)

def factorAgreement (p Q m N B D V : PTm n) :=
  let d := m*N
  let F := blockMetric Q m N
  modAt p one (matMul F (matMul B D d d d) d d d) (matMul F V d d d) d d

ipra_subst lookupData [phi,subst_ap2,subst_integralRect,subst_matEq,subst_matMul,
  subst_tensorLookup,subst_identityMat]
ipra_subst factorAgreement [subst_modAt,subst_matMul,subst_blockMetric]

theorem lookup_data (d : Γ ⊢[PRAAx] selectionData p h M T f H X E a C r) :
    Γ ⊢[PRAAx] lookupData p M f H r (tensorInverse p h M T f H X r) := by
  ipra_obtain ⟨hp,hh,level,size,ht,hx,rows,norm,_⟩ := d
  exact .andI size (tensor_lookup_inverse r hp hh level size ht hx rows norm)

theorem norm_product (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (b : Γ ⊢[PRAAx] traceBasis E a C N)
    (e : Γ ⊢[PRAAx] f*r ≐ N) (d : Γ ⊢[PRAAx] lookupData p M f H r R)
    (q : Γ ⊢[PRAAx] projectors normSlots p E a C N f s)
    (tests : Γ ⊢[PRAAx] normTests p E C N f s M H r Q)
    (x : Γ ⊢[PRAAx] Tuple.valid p m f t) (y : Γ ⊢[PRAAx] Tuple.valid p m f u)
    (prod : Γ ⊢[PRAAx] v ≐ Tuple.translate false p m f t u)
    (l : Γ ⊢[PRAAx] B ≐ tupleLift normSlots p E C m N f s t)
    (g : Γ ⊢[PRAAx] D ≐ tupleLift normSlots p E C m N f s u)
    (z : Γ ⊢[PRAAx] V ≐ tupleLift normSlots p E C m N f s v) :
    Γ ⊢[PRAAx] factorAgreement p Q m N B D V := by
  ipra_rw [prod] at z using [subst_tupleLift]
  ipra_rw [← e] at b using [subst_traceBasis]
  ipra_rw [← e] at q using [subst_projectors]
  ipra_rw [← e] at tests using [subst_normTests]
  ipra_rw [← e] at l using [subst_tupleLift]
  ipra_rw [← e] at g using [subst_tupleLift]
  ipra_rw [← e] at z using [subst_tupleLift]
  ipra_rw [← e] using [subst_factorAgreement]
  refine modAt_of_readRows hp d.andE₂.andE₁ d.andE₂.andE₂ ?_
  unfold readRowTests
  ipra_enter [hi] with [hp,hm,room,b,d,q,tests,x,y,l,g,z] using [subst_prime,subst_traceBasis,
    subst_lookupData,subst_projectors,subst_normTests,Tuple.subst_valid,subst_tupleLift,
    Tuple.subst_translate,subst_modAt,subst_matMul,subst_readRow,subst_blockMetric,
    subst_nextRow,subst_tensorLookup]
  ipra_scope _ _ _ shifting [H]
  have row := tensor_lookup_row H' hp d.andE₁ hi
  have test := norm_test_at tests row.andE₁ row.andE₂.andE₁
  have xi := tuple_read_at hp hm room b x q test row.andE₁ l
  have yi := tuple_read_at hp hm room b y q test row.andE₁ g
  have zi := tuple_read_at hp hm room b (Tuple.translate_valid false hp.andE₁ x y) q test row.andE₁ z
  exact readRow_factor_at hp row.andE₂.andE₂
    (same_coded_action hp (coded_product hp hm room x y row.andE₁ xi yi) zi)

#print axioms subst_lookupData
#print axioms subst_factorAgreement
#print axioms lookup_data
#print axioms norm_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
