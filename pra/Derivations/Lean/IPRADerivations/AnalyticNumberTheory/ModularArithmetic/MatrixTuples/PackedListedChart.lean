import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartPush
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedInvariance

/-! # The high precision filter in scaled coordinates

For every integral point in a selected cell the filter can be
read before returning to the original lattice. Only the trace
signature enters the test. The signed weight is still evaluated
at the actual residue in the original lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 27400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (contains)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (integralRect condVal condVal_one)
open RationalMatrixValuation (eqAt traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x X i w j Y : PTm n}

theorem chartHit.localUnit (hp : Γ ⊢[PRAAx] prime p)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i w j)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m Y ≐ j) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m Y) ≐ one := by
  have inv : Γ ⊢[PRAAx] frameTest (pieceModulus p a) m m (localPack p (a+pieceDepth a) m m Y) ≐ one := by
    ipra_rw [code] using [subst_frameTest]
    exact hit.andE₂.andE₁
  have u := unimodular_of_frameTest hp (le_trans (pieceDepth_pos a) (le_add_left _ a)) iy inv
  exact frameTest_of_section hp iy u.andE₂.andE₁ (eqAt hp u.andE₂.andE₂.andE₁)

theorem chartHit.listed (D W : PTm 2) (h u R t N v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i w j)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m Y ≐ j) :
    let z := readingContext p a m h u R t
    let k := signatureDepth a m h
    let b := localPack p k m m (piecePush p a m (fstT w) Y)
    Γ ⊢[PRAAx] inst2 (listedWeights D W) b (listedArgs N z v) ≐
      condVal (contains (highKey D) N z (traceSignature p k m (m+a) Y)) (inst2 W b v) scalarZero := by
  ipra_obtain ⟨ik,_,_,_,tr⟩ := chartHit.push hp tab hi hit iy code
  exact (listedWeights.at_trace_class D W a h u R t N v hp hm ik iy tr).eqTrans
    (condVal_one (eqb_of_eq (chartHit.localUnit hp hit iy code)))

#print axioms chartHit.localUnit
#print axioms chartHit.listed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
