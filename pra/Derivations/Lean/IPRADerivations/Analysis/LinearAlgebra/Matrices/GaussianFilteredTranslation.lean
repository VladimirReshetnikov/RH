import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTranslationBound

/-! # Estimating the projected discrepancy on sampled translations

Test only retained multipliers i and the arguments t on one axis.
After these tests, the regular projector is used only through its
support, symmetry and idempotence. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous hiding total subst_total
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianMatrixEnergy
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArgmin (subst_rationalLE)
open RationalArithmetic (subst_multiply)
open RationalMatrixAlgebra
open RationalMatrixFamilies (supportedOn subst_supportedOn subst_parameters)
open RationalProjectedEnergy.Regular (central centralKernel subst_centralKernel convolutionIdempotent)
open RationalSignedPairing (moved_at)
open RationalSymmetricFactorization (symmetric subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U T K : PTm 2}
  {W m s u t b q p d f i x y : PTm n} {side : Bool}

namespace GaussianMatrixEnergy

def retainedTranslations (side : Bool) (U T K : PTm 2) (W m s q p d f b u t x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let z := args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  let e := errorData (identityMat (Syn.shift m)) (Syn.shift W) (Syn.shift m) (Syn.shift s)
    (Syn.shift u) (Syn.shift t)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    translationEntries (errors U T) (factor side) (inst2 T (var 0) (Syn.shift t)) (Syn.shift s)
      N (var 0) e z z (pw (Syn.shift b) (num 31)))

ipra_subst retainedTranslations [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,
  Simultaneous.subst_args,subst_factorRank,subst_inst2,subst_translationEntries,subst_identityMat,
  subst_errorData]

theorem retainedTranslations_at (h : Γ ⊢[PRAAx] retainedTranslations side U T K W m s q p d f b u t x y)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (hx : Γ ⊢[PRAAx] neg (inst2 K (leftRank q p d f i) x ≐ zero))
    (hy : Γ ⊢[PRAAx] neg (inst2 K (rightRank q p d f i) y ≐ zero)) :
    let z := args q p d f
    let e := errorData (identityMat m) W m s u t
    Γ ⊢[PRAAx] translationEntries (errors U T) (factor side) (inst2 T i t) s
      (Simultaneous.total q p d f) i e z z (pw b (num 31)) := by
  ipra_elim h at i with [hi,hx,hy] using [retainedTranslations,Simultaneous.subst_total,
    Simultaneous.subst_args,subst_factorRank,factorRank,subst_inst2,subst_translationEntries,
    subst_identityMat,subst_errorData]

end GaussianMatrixEnergy

namespace RationalProjectedEnergy.ProjectionData

theorem filtered_defectBounds (P : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ky : Γ ⊢[PRAAx] neg (inst2 K zero y ≐ zero))
    (h : Γ ⊢[PRAAx] retainedTranslations side U T K W m s q p d f b u t x y)
    (support : Γ ⊢[PRAAx] supportedOn P.coeff (factor side) (Simultaneous.total q p d f)
      P.coeffArg (args q p d f) zero)
    (hc : Γ ⊢[PRAAx] central P.coeff (Simultaneous.total q p d f) (args q p d f) P.coeffArg)
    (hi : Γ ⊢[PRAAx] convolutionIdempotent P.coeff (Simultaneous.total q p d f) (args q p d f) P.coeffArg) :
    Γ ⊢[PRAAx] (P.filtered K q p d f x y).defectBounds side (sgB K) U T W m s
      (Simultaneous.total q p d f) b u t (args q p d f) (factorModulus side x y) := by
  let N := Simultaneous.total q p d f
  let M := centralKernel P.coeff N (args q p d f) P.coeffArg
  have reg := P.withKernel_tests hq hp hc hi
  have hs : Γ ⊢[PRAAx] symmetric M N := reg.andE₂.andE₁
  have idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N := reg.andE₂.andE₂.andE₁
  unfold M N at hs idem
  dsimp only [defectBounds,filtered,residualBounds,levelBounds]
  ipra_enter [hj] with [hq,hp,ky,h,support,hs,idem] using [Samples.subst_length,Samples.subst_data,
    subst_retainedTranslations,Simultaneous.subst_total,Simultaneous.subst_args,subst_factorModulus,
    subst_inst2,subst_rationalLE,subst_multiply,subst_natCode,subst_total,subst_residualData,
    subst_identityMat,subst_parameters,subst_rawData,subst_symmetric,subst_supportedOn,subst_matEq,
    subst_matMul,subst_centralKernel,subst_average,subst_errorData]
  ipra_scope j sh Δ shifting [d,f]
  have pos := Samples.size_pos d' f' hp ky
  have row := Samples.locate_spec hq hp pos hj
  ipra_rw [residuals_at,moved_at,moved_at,mixed_at] using [subst_rationalLE,subst_multiply,
    subst_total,subst_residual]
  exact translation_total side hq hp row.andE₁ (Samples.retained side hq hp pos hj) support
    (retainedTranslations_at h row.andE₁ row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂) hs idem

#print axioms GaussianMatrixEnergy.retainedTranslations_at
#print axioms filtered_defectBounds

end RationalProjectedEnergy.ProjectionData

end LeanProofs.IPRA.Analysis
