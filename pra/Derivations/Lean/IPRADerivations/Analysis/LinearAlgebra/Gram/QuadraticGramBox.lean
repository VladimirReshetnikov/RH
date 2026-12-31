import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticGramColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowEnergy

/-! # Trace energies of the two computed arrays

The integer coordinates read from either array represent the actual
Gram image block as a rational column. A bound on the squared norm
of the whole frame therefore gives both entrywise estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.QBody (fromColumns from_columns_at rowVector rowEnergy boundedEnergy)
open RationalArgmin (rationalLE transitive)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalSignedInteger (natCode subst_natCode natCode_order)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramArray (Y : PTm 2) := fromColumns (gramColumns Y)

def translatedArray (Y V : PTm 2) := fromColumns (translatedColumns Y V)

theorem column_match (W : PTm 2) (f t k v : PTm n)
    (e : Γ ⊢[PRAAx] inst2 W k t ≐ v) (a : Γ ⊢[PRAAx] integerRect v (two*f) one) :
    Γ ⊢[PRAAx] matEq (rowVector (fromColumns W) f t k) v (two*f) one := by
  refine matEq_trans (from_columns_at W f t k ?_) (matEq_of_eq e)
  ipra_rw [e] using [subst_integerRect]
  exact a

theorem gram_arrays_at (Y V : PTm 2) (H U f E x i k : PTm n)
    (a : Γ ⊢[PRAAx] shortFrame Y V H U (two*f) E x i) (hf : Γ ⊢[PRAAx] le one f)
    (hk : Γ ⊢[PRAAx] lt k (U*U)) :
    let h := two*f
    let t := pairT i (frameArgs H U h x)
    Γ ⊢[PRAAx] matEq (rowVector (gramArray Y) f t k) (referenceBlock Y H U h x i k) h one ⋏
      matEq (rowVector (translatedArray Y V) f t k) (shiftedBlock Y V H U h x i k) h one := by
  have pos := Common.one_le_mul _ _ Common.one_le_two hf
  have blocks := integral_blocks Y V H U _ E x i k a pos hk
  exact .andI (column_match _ f _ k _ (gram_columns_at Y H U _ x i k) blocks.andE₁)
    (column_match _ f _ k _ (translated_columns_at Y V H U _ x i k) blocks.andE₂)

theorem gram_energy_at (Y V : PTm 2) (H U f E w b x i k : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H (two*f)) (hp : Γ ⊢[PRAAx] positivePivots H (two*f))
    (ht : Γ ⊢[PRAAx] matTrace H (two*f) ≐ natCode w)
    (hf : Γ ⊢[PRAAx] le one f) (cap : Γ ⊢[PRAAx] le (E*(E*((U*(two*f))*(U*w)))) (b*b))
    (a : Γ ⊢[PRAAx] shortFrame Y V H U (two*f) E x i)
    (hk : Γ ⊢[PRAAx] lt k (U*U)) :
    let t := pairT i (frameArgs H U (two*f) x)
    Γ ⊢[PRAAx] rowEnergy (gramArray Y) H b f t k ⋏ rowEnergy (translatedArray Y V) H b f t k := by
  have blocks := gram_arrays_at Y V H U f E x i k a hf hk
  have pos := Common.one_le_mul _ _ Common.one_le_two hf
  have hj := (div_mod_at (x := k) (lt_factor_right hk)).andE₂
  have energy := short_blocks H (inst2 Y i x) (inst2 V (rem k U) (pairT i x))
    U (two*f) _ _ E w hs hp ht a.andE₁ pos (kron_quo_lt hk) hj
  have bound := natCode_order _ _ cap
  exact .andI (rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm blocks.andE₁))
    (transitive energy.andE₁ bound))
    (rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm blocks.andE₂))
      (transitive energy.andE₂ bound))

theorem gram_energy (Y V : PTm 2) (H U f E w b x i : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H (two*f)) (hp : Γ ⊢[PRAAx] positivePivots H (two*f))
    (ht : Γ ⊢[PRAAx] matTrace H (two*f) ≐ natCode w)
    (hf : Γ ⊢[PRAAx] le one f) (cap : Γ ⊢[PRAAx] le (E*(E*((U*(two*f))*(U*w)))) (b*b))
    (a : Γ ⊢[PRAAx] shortFrame Y V H U (two*f) E x i) :
    let t := pairT i (frameArgs H U (two*f) x)
    Γ ⊢[PRAAx] boundedEnergy (gramArray Y) H b (U*U) f t ⋏
      boundedEnergy (translatedArray Y V) H b (U*U) f t := by
  dsimp only [boundedEnergy]
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hk] with [hs,hp,ht,hf,cap,a] using [subst_symmetric,subst_positivePivots,
      subst_matTrace,subst_natCode,subst_shortFrame,subst_frameArgs,subst_pairT]
    have p := gram_energy_at Y V _ _ _ _ _ _ _ _ _ hs hp ht hf cap a hk
  · exact p.andE₁
  · exact p.andE₂

#print axioms column_match
#print axioms gram_arrays_at
#print axioms gram_energy_at
#print axioms gram_energy

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
