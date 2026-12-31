import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGlobalClassFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPatchedFrame

/-! # Short frames for the class calculation

Each row gives a global frame Y and local matrices L at the primes
through D. The inverse approximations are computed from these data.
No auxiliary rational columns or integral Gram arrays are inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalArgmin (rationalLE subst_rationalLE)
open RationalProjectedEnergy (shortFrame subst_shortFrame blockNorm subst_blockNorm
  equalGramData subst_equalGramData)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classFrame (Y L : PTm 2) (E a C U h D R x i : PTm n) :=
  let H := basisTraceGram E C h
  let y := inst2 Y i x
  regularGL E a U h y ⋏ frameTests L E a H y U h D (pairT i (payload U h D x)) ⋏
    rationalLE (blockNorm H y U h) (natCode R)

ipra_subst classFrame [subst_regularGL,subst_inst2,subst_frameTests,subst_basisTraceGram,
  subst_pairT,subst_payload,subst_rationalLE,subst_blockNorm,subst_natCode]

def classFactor (Y L : PTm 2) (E a C U h D x i j : PTm n) :=
  let t := payload U h D x
  globalFactor L E a (basisTraceGram E C h) U h D (inst2 Y i x) (inst2 Y j x) (pairT i t) (pairT j t)

ipra_subst classFactor [subst_globalFactor,subst_basisTraceGram,subst_inst2,subst_pairT,subst_payload]

variable {Y L : PTm 2} {E a C U h D R x i j : PTm n}

theorem read_class_frame (f : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i) :
    let H := basisTraceGram E C h
    let t := payload U h D x
    let y := inst2 (readRow Y) i t
    Γ ⊢[PRAAx] regularGL E a U h y ⋏ frameTests L E a H y U h D (pairT i t) ⋏
      rationalLE (blockNorm H y U h) (natCode R) := by
  dsimp only
  ipra_rw [read_row Y i U h D x] using [subst_regularGL,subst_frameTests,subst_rationalLE,
    subst_blockNorm]
  exact f

theorem short_of_class (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i) :
    Γ ⊢[PRAAx] shortFrame (readRow Y) (patchProgram Y L) (basisTraceGram E C h) U h R
      (payload U h D x) i := by
  have z := read_class_frame f
  have v := patched_program (Γ := Γ) Y L i U h D x
  exact .andI z.andE₂.andE₂ (.andI (global_gram b z.andE₁ z.andE₂.andE₁)
    (global_images b z.andE₁ z.andE₂.andE₁ v))

theorem class_factor (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i)
    (r : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x j)
    (e : Γ ⊢[PRAAx] equalGramData (readRow Y) (patchProgram Y L) (basisTraceGram E C h)
      U h (payload U h D x) i j) :
    Γ ⊢[PRAAx] classFactor Y L E a C U h D x i j := by
  have y := read_class_frame l
  have z := read_class_frame r
  have fac := global_factor_of_gram _ _ L E a C U h D _ i j b y.andE₁ z.andE₁
    y.andE₂.andE₁ z.andE₂.andE₁ (patched_program Y L i U h D x) (patched_program Y L j U h D x) e
  ipra_rw [read_row Y i U h D x,read_row Y j U h D x] at fac using [subst_globalFactor,subst_inst2,
    subst_pairT,subst_payload]
  exact fac

theorem class_factor_of_blocks (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i)
    (r : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x j)
    (e : Γ ⊢[PRAAx] RationalProjectedEnergy.equalBlocks (readRow Y) (patchProgram Y L)
      (basisTraceGram E C h) U h (payload U h D x) i j) :
    Γ ⊢[PRAAx] classFactor Y L E a C U h D x i j := by
  refine class_factor b l r ?_
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,_,_,unit,d⟩
  have nz := RationalSymmetricFactorization.symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have y := RationalProjectedEnergy.regular_gram star nz (read_class_frame l).andE₁.andE₁
  have z := RationalProjectedEnergy.regular_gram star nz (read_class_frame r).andE₁.andE₁
  exact RationalProjectedEnergy.gram_data_of_blocks _ _ _ _ _ _ _ _ _ _ hh unit y z e

#print axioms subst_classFrame
#print axioms subst_classFactor
#print axioms read_class_frame
#print axioms short_of_class
#print axioms class_factor
#print axioms class_factor_of_blocks

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
