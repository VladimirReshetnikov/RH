import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTranslationCaps

/-! # From a single fiber to a projected Gaussian residual

The selected raw family and the full family agree on every
translated index used by the supported projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args subst_args permutation factor)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted)
open RationalMatrixFamilies (supportedOn rowBody mix)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalProjectedEnergy.Regular (gate gate_at centralKernel translatedError translated_bound
  factor_fixed)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E X test c : PTm 2}
  {q p d f i s V e z D w : PTm n}

theorem translation_correct (side : Bool) (E : PTm 2) (V s e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i (args q p d f)) z ≐ one) :
    let u := args q p d f
    let tag := factor side
    let X := selected (gate side test) E
    Γ ⊢[PRAAx] translatedError (realifiedRows X) (realifiedRows E) (restrictedDiscrepancies E tag) tag
      (realified V s s) (s*two) (Simultaneous.total q p d f) i (pairT s (selectionData s (pairT u z) e))
      (pairT s e) (restrictedData V s i e u u) u u zero := by
  dsimp only [translatedError]
  ipra_enter [ht,hit] with [hq,hp,hi,keep] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_inst2,subst_restrictedData,subst_realified,subst_matEq,subst_selectionData,subst_matMul,
    RationalMatrixTraceAndProjectors.subst_matSub]
  have gateHit := (gate_at side test _ _ _).eqTrans
    ((congrInst2 test (factor_fixed side hq hp hi ht hit) (.eqRefl _)).eqTrans keep)
  refine matEq_trans (matEq_of_eq (restricted_hit E _ _ _ _ _ hit))
    (matEq_trans (realified_residual _ _ _ _) (matEq_symm ?_))
  refine matSub_congr_matEq (matMul_congr_right _ _ _ _ (matEq_of_eq (realifiedRows_at E _ _ _))) ?_
  ipra_rw [realifiedRows_at,selected_hit E _ _ gateHit] using [subst_matEq,subst_realified]
  exact matEq_refl _ _ _

private theorem projected_residual (c E X : PTm 2) (V s M i N w e x : PTm n) :
    let k := s*two
    let R := matMul (realified V s s) (weighted c (realifiedRows E) N w (pairT s e) k) k k k
    let A := average c E N w e s
    let B := average rowBody X N (pairT M i) x s
    Γ ⊢[PRAAx] matEq (matSub R (mix (realifiedRows X) M k N (pairT s x) i) k k)
      (realified (residual V A B s) s s) k k := by
  intro k R A B
  refine matEq_trans ?_ (matEq_symm (realified_residual V A B s))
  exact matSub_congr_matEq (matMul_congr_right _ _ _ _
    (weighted_of_realizes c w (realizes_realifiedRows E _ _ _)))
    (weighted_of_realizes rowBody _ (realizes_realifiedRows X _ _ _))

theorem translation_total (side : Bool)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (keep : Γ ⊢[PRAAx] inst2 test (inst2 (factor side) i (args q p d f)) z ≐ one)
    (support : Γ ⊢[PRAAx] supportedOn c (factor side) (Simultaneous.total q p d f) w (args q p d f) zero)
    (h : Γ ⊢[PRAAx] translationEntries E (factor side) V s (Simultaneous.total q p d f)
      i e (args q p d f) (args q p d f) D) :
    let N := Simultaneous.total q p d f
    let u := args q p d f
    let M := centralKernel c N u w
    let X := selected (gate side test) E
    let A := average c E N w e s
    let B := average rowBody X N (pairT M i) (selectionData s (pairT u z) e) s
    (Γ ⊢[PRAAx] symmetric M N) → (Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total (residual V A B s) s s)) (natCode s)) := by
  intro N u M X A B hs idem
  have correction := translation_correct side E V s e hq hp hi keep
  exact total_of_norm (projected_residual _ _ _ _ _ _ _ _ _ _ _)
    (translated_bound hq hp hi (sym _) (pivots _) (sym _) (pivots _) support correction
      (restricted_caps h) hs idem)

#print axioms translation_correct
#print axioms translation_total

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
