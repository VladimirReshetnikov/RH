import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGramCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSampledRotationTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredModels

/-! # Testing the action on the compressed Gram matrix

At each retained simultaneous matrix rank the subgroup gate is one.
The Gram bound then needs just the difference between acting on the
compressed identity and compressing the action. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous hiding total subst_total
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianMatrixEnergy
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowBody subst_parameters)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData subst_rawData)
open RationalProjectedEnergy.Regular (gate gate_at)
open RationalSignedPairing (moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U T K test : PTm 2}
  {N W m s u t b q p d f i a z x y D : PTm n}

namespace GaussianMatrixEnergy

def compressedDifference (U T : PTm 2) (W m s u t i : PTm n) :=
  let H := identityMat m
  residual (inst2 T i t) (compressed H W H m s) (compressed H W (inst2 U i u) m s) s

ipra_subst compressedDifference [subst_residual,subst_inst2,subst_compressed,subst_identityMat]

theorem gram_at_retained (side : Bool) (hi : Γ ⊢[PRAAx] lt i N)
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i a) z ≐ one)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total (compressedDifference U T W m s u t i) s s))
      (natCode s)) :
    let A := average rowBody (rawFamily side test U T) N (pairT (identityMat N) i)
      (rawData W m s u t a z) s
    let X := residual (inst2 T i t) (gramError (identityMat m) W m s) A s
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total X s s)) (natCode s) := by
  intro A X
  have hit := (gate_at side test i a z).eqTrans keep
  have e := (selected_hit (errors U T) s (errorData (identityMat m) W m s u t) hit).eqTrans
    (errors_at U T (identityMat m) W m s u t i)
  have avg := identity_average (rawFamily side test U T) s (rawData W m s u t a z) hi
  unfold rawFamily rawData at avg
  ipra_rw [e] at avg using [subst_matEq,subst_realified]
  have eq := gram_cancellation (inst2 T i t) (compressed (identityMat m) W (identityMat m) m s)
    (compressed (identityMat m) W (inst2 U i u) m s) avg
  exact rationalLE_congr (multiply_rationalEq_congr (rationalEq_refl _) eq).eqSymm (.eqRefl _) h

def retainedGram (U T K : PTm 2) (W m s q p d f b u t x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  let E := compressedDifference U T (Syn.shift W) (Syn.shift m) (Syn.shift s) (Syn.shift u)
    (Syn.shift t) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    rationalLE (multiply (natCode (pw (Syn.shift b) (num 31))) (total E (Syn.shift s) (Syn.shift s)))
      (natCode (Syn.shift s)))

ipra_subst retainedGram [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,subst_factorRank,
  subst_inst2,subst_compressedDifference,subst_rationalLE,subst_natCode,subst_multiply,subst_total]

theorem retainedGram_at (h : Γ ⊢[PRAAx] retainedGram U T K W m s q p d f b u t x y)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (hx : Γ ⊢[PRAAx] neg (inst2 K (leftRank q p d f i) x ≐ zero))
    (hy : Γ ⊢[PRAAx] neg (inst2 K (rightRank q p d f i) y ≐ zero)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 31)))
      (total (compressedDifference U T W m s u t i) s s)) (natCode s) := by
  ipra_elim h at i with [hi,hx,hy] using [retainedGram,Simultaneous.subst_total,subst_inst2,
    subst_factorRank,factorRank,subst_rationalLE,subst_natCode,subst_multiply,subst_total,
    subst_compressedDifference]

end GaussianMatrixEnergy

namespace RationalProjectedEnergy.ProjectionData

theorem filtered_gramBounds (P : ProjectionData n) (side : Bool)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ky : Γ ⊢[PRAAx] neg (inst2 K zero y ≐ zero))
    (h : Γ ⊢[PRAAx] retainedGram U T K W m s q p d f b u t x y) :
    Γ ⊢[PRAAx] (P.filtered K q p d f x y).gramBounds side (sgB K) U T W m s
      (Simultaneous.total q p d f) b u t (args q p d f) (factorModulus side x y) := by
  dsimp only [gramBounds,filtered,residualBounds,levelBounds]
  ipra_enter [hj] with [hq,hp,ky,h] using [Samples.subst_length,Samples.subst_data,subst_retainedGram,
    Simultaneous.subst_total,Simultaneous.subst_args,subst_factorModulus,subst_inst2,subst_rationalLE,subst_multiply,
    subst_natCode,subst_total,subst_residualData,subst_gramError,subst_identityMat,subst_parameters,
    subst_rawData]
  ipra_scope j sh Δ shifting [d,f]
  have pos := Samples.size_pos d' f' hp ky
  have row := Samples.locate_spec hq hp pos hj
  ipra_rw [residuals_at,moved_at,moved_at,mixed_at] using [subst_rationalLE,subst_multiply,
    subst_total,subst_residual]
  exact gram_at_retained side row.andE₁ (Samples.retained side hq hp pos hj)
    (retainedGram_at h row.andE₁ row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂)

#print axioms GaussianMatrixEnergy.gram_at_retained
#print axioms filtered_gramBounds

end RationalProjectedEnergy.ProjectionData

end LeanProofs.IPRA.Analysis
