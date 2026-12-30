import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNoisyRecovery
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianKernelContraction

/-! # Two approximate kernel identities at a column maximum

Only samples at least as large as the tolerance need a kernel
comparison. The parameter table u can choose different inputs
for each column. -/

set_option autoImplicit false
set_option maxHeartbeats 1760000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalMetric (qnormSq squaredTolerance subst_qnormSq subst_squaredTolerance)
open GaussianRationalRelativeNormAlgebra (kernelTest subst_kernelTest kernel_contraction tolerance_nonneg)
open RationalArgmin (rationalLE subst_rationalLE transitive total)
open RationalDivision (rationalEq_refl)
open RationalOrderLaws (rationalLE_of_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A D C g t u : PTm 2}
  {N M x L y w S B T Y W m k : PTm n}

def kernelAt (P A D C g t u : PTm 2) (N M x L S Y W m j B T : PTm n) :=
  let p := pairedPeak Y m j
  let v := pairedValue Y p j
  lt p m ⟶ rationalLE (squaredTolerance B T) (qnormSq v) ⟶
    kernelTest P A D C g t N M (inst2 u j x) L v (pairedValue W p j) S B T

def kernelChecks (P A D C g t u : PTm 2) (N M x L S Y W m k B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ kernelAt P A D C g t u
    (Syn.shift N) (Syn.shift M) (Syn.shift x) (Syn.shift L) (Syn.shift S)
    (Syn.shift Y) (Syn.shift W) (Syn.shift m) (var 0) (Syn.shift B) (Syn.shift T))

ipra_subst kernelAt [subst_pairedPeak,subst_pairedValue,subst_rationalLE,subst_qnormSq,
  subst_squaredTolerance,subst_kernelTest,subst_inst2]
ipra_subst kernelChecks [Syn.shift_subst,Syn.subst_shift,subst_kernelAt]

theorem control_of_kernels (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T)
    (hl : Γ ⊢[PRAAx] le one L) (room : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (test : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y) ⟶
      kernelTest P A D C g t N M x L y w S B T) :
    Γ ⊢[PRAAx] controlled y w B T := by
  have split := total (Γ := Γ) (qnormSq y) (squaredTolerance B T)
  ipra_rcases split as small | large with [hn,ht,hl,room,test]
  · exact .orI₁ small
  · exact .orI₂ (transitive (kernel_contraction hn ht hl room large (test.impE large))
      (rationalLE_of_add_nonneg (tolerance_nonneg B ht) (rationalEq_refl _)))

theorem paired_of_kernels (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T)
    (hl : Γ ⊢[PRAAx] le one L) (room : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (h : Γ ⊢[PRAAx] kernelChecks P A D C g t u N M x L S Y W m k B T) :
    Γ ⊢[PRAAx] pairedTolerances Y W m k B T := by
  unfold pairedTolerances
  ipra_enter [hj] with [hn,ht,hl,room] using [subst_pairedAt,PTm.subst_mul,InductTactics.subst_two]
  have test := h.allOpen.wk.impE hj
  unfold kernelAt at test
  unfold pairedAt
  ipra_enter [hp] with [hn,ht,hl,room,test]
  exact control_of_kernels hn ht hl room (test.impE hp)

#print axioms control_of_kernels
#print axioms paired_of_kernels

end LeanProofs.IPRA.Analysis.RationalColumnPeak
