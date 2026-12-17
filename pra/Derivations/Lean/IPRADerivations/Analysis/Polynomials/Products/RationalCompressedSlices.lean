import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedResponse
import IPRADerivations.Analysis.Polynomials.Products.RationalFrameWeights
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedCompression

/-! # Compression of coefficient maps

Store the response maps as polynomial entries, reduce each one
modulo the same integral monic equation, and read the slices back.
The resulting maps factor the compressed prefix through the original
measurement matrix and keep the same local weight. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalDivision (rationalEq_of_eq)
open RationalFullRankSolver (leftInverse)
open RationalIntegralColumns (weightedTail weightedRow subst_weightedTail)
open RationalLocalInversion (integral_scale_at)
open RationalMatrixAlgebra
open RationalScalarRows (compressedTable weighted_compressed_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q F m A D E W G h L k l e d t i u : PTm n}

private def mapCoefficient : PTm 2 :=
  let a := var 1
  cell (entry (fstT a) (var 0)) (fstT (sndT a)) (sndT (sndT a))

private def mapBody : PTm 3 :=
  sequence mapCoefficient (succ (sndT (var 2))) (pairT (fstT (var 2)) (pairT (var 0) (var 1)))

def mapTable (E h L e : PTm n) := table mapBody h L (pairT E e)

private def readSliceBody : PTm 2 :=
  let a := var 1
  slice (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0)

def sliceList (D h L d : PTm n) :=
  sequence readSliceBody (succ d) (pairT D (pairT h L))

def compressedMaps (F m E h L e d : PTm n) :=
  sliceList (compressedTable F m (mapTable E h L e) h L e d) h L d

ipra_subst mapTable
ipra_subst sliceList
ipra_subst compressedMaps

theorem mapTable_at (E : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i L)
    (hu : Γ ⊢[PRAAx] lt u (succ e)) :
    Γ ⊢[PRAAx] entry (cell (mapTable E h L e) t i) u ≐ cell (entry E u) t i := by
  have c : Γ ⊢[PRAAx] cell (mapTable E h L e) t i ≐
      sequence mapCoefficient (succ e) (pairT E (pairT t i)) := by
    refine (table_lookup mapBody h L _ t i ht hi).eqTrans ?_
    ipra_eval [mapBody]
  refine (entry_congr c (.eqRefl _)).eqTrans ((sequence_decode mapCoefficient hu).eqTrans ?_)
  ipra_eval [mapCoefficient]

theorem sliceList_at (D h L : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] entry (sliceList D h L d) u ≐ slice D h L u := by
  refine (sequence_decode readSliceBody hu).eqTrans ?_
  ipra_eval [readSliceBody]

theorem recover_slice (E h L : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ e)) :
    Γ ⊢[PRAAx] matEq (entry E u) (slice (mapTable E h L e) h L u) h L := by
  unfold matEq matEqRow
  ipra_enter [ht,hi] with [hu]
  exact rationalEq_of_eq ((slice_at _ _ ht hi).eqTrans (mapTable_at _ ht hi hu)).eqSymm

theorem maps_response (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k e) :
    Γ ⊢[PRAAx] response A (mapTable E h L e) W h L k e := by
  unfold response
  ipra_enter [hu] with [maps] using [subst_sliceMaps]
  exact matEq_trans (sliceMaps_at maps hu).andE₂ (matMul_congr_left _ _ _ _ (recover_slice _ _ _ hu))

theorem maps_weighted (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k e) :
    Γ ⊢[PRAAx] weightedTail p q (mapTable E h L e) h zero L e := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [ht,hi,_low,hu] with [maps] using [subst_sliceMaps,RationalWeightedLocal.subst_weighted]
  exact RationalWeightedLocal.congr _ (.eqRefl _) (mapTable_at _ ht hi hu)
    (integral_scale_at (sliceMaps_at maps hu).andE₁ ht hi)

theorem slices_of_response (act : Γ ⊢[PRAAx] response A D W h L k d)
    (src : Γ ⊢[PRAAx] weightedTail p q D h zero L d) :
    Γ ⊢[PRAAx] sliceMaps p q A (sliceList D h L d) W h L k d := by
  unfold sliceMaps
  ipra_enter [hu] with [act,src] using [subst_response,subst_weightedTail]
  ipra_scope v sh Δ shifting [D,h,L]
  have e := sliceList_at D' h' L' hu
  refine .andI ?_ ?_
  · ipra_rw [e] using [subst_integralRect,RationalLocalInversion.subst_scaleMat]
    exact weighted_slice src hu
  · ipra_rw [e] using [subst_matEq,subst_matMul]
    exact response_at act hu

theorem compressed_slices (d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (hk : Γ ⊢[PRAAx] le k l) (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k e) :
    Γ ⊢[PRAAx] sliceMaps p q (compressedTable F m A h l e d) (compressedMaps F m E h L e d)
      W h L k d :=
  slices_of_response (compressed_response F d hm hd hk (maps_response maps))
    (weighted_compressed_tail d hp hm hf (maps_weighted maps))

theorem compressed_onFrame (d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (src : Γ ⊢[PRAAx] onFrame p q D G h L e) :
    Γ ⊢[PRAAx] onFrame p q (compressedTable F m D h L e d) G h L d := by
  have act : Γ ⊢[PRAAx] response (changeTable D (leftInverse G L L) h L L e)
      D (leftInverse G L L) h L L e := by
    apply response_of_values
    exact .allI (.impI (.allI (.impI (.allI (.eqRefl _)))))
  exact onFrame_of_response hp (compressed_response F d hm hd (le_refl L) act)
    (weighted_compressed_tail d hp hm hf (weighted_inverse src))

#print axioms compressed_slices
#print axioms compressed_onFrame

end LeanProofs.IPRA.Analysis.RationalGraphColumns
