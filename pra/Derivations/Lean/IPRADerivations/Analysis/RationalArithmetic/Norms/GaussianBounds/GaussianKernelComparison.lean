import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedDifference
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianApproximateComparison

/-! # Summing the effect of changing a kernel

For each outer sample, two kernels lie close to a common reference.
We use the sum of the pointwise allowances within each inner sum.
Neither the translated values nor the kernels need to be constant
across the outer samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1620000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {P A D C g t : PTm 2} {N M x L y S : PTm n}

def kernelBody (P A t : PTm 2) : PTm 2 :=
  sum (qmul P A) (fstT (var 1)) (inst2 t (var 0) (sndT (var 1)))

def kernelSum (P A t : PTm 2) (N M x : PTm n) :=
  sum (kernelBody P A t) N (pairT M x)

def comparisons (P A D C g t : PTm 2) (N M x L y S : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let z := inst2 t (var 0) (Syn.shift x)
    comparisonPieces P A D C g (Syn.shift M) z (Syn.shift L) (Syn.shift y) ⋏
    le (ap2 (sumF g) (Syn.shift M) z) (Syn.shift S))

ipra_subst kernelSum [subst_sum,subst_pairT]
ipra_subst comparisons [Syn.shift_subst,Syn.subst_shift,subst_comparisonPieces,subst_inst2,
  subst_le,subst_ap2]

theorem kernelBody_at (P A t : PTm 2) (M i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (kernelBody P A t) i (pairT M x) ≐
      sum (qmul P A) M (inst2 t i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT M x] (kernelBody P A t) ≐ _
  simp only [kernelBody,subst_sum,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact sum_index_congr _ (fst_pair _ _) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem kernel_differences (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] comparisons P A D C g t N M x L y S) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      relative (inst2 (qsub (kernelBody P A t) (kernelBody P D t)) (var 0) (Syn.shift (pairT M x)))
        (Syn.shift (two*(two*(two*S)))) (Syn.shift L) (Syn.shift y)) := by
  ipra_enter [hi] with [hl] using [subst_relative,subst_inst2,subst_pairT,
    PTm.subst_mul,InductTactics.subst_two]
  have data := h.allOpen.wk.impE hi
  have hb := comparison_sum hl data.andE₁
  have cap := mul_le_mul_left two (mul_le_mul_left two (mul_le_mul_left two data.andE₂))
  simp only [inst2,subst_qsub]
  exact relative_congr (qsub_congr (kernelBody_at _ _ _ _ _ _) (kernelBody_at _ _ _ _ _ _)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (relative_weight_mono _ _ _ _ _ cap hb)

#print axioms kernelBody_at
#print axioms kernel_differences

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
