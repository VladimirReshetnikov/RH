import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNoisyRecovery
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianUniformMeanNorm

/-! # Controlling complex samples by finite averages

Only significant samples need the averaging identity. For these
it is enough to estimate each summand before averaging. The number
of summands does not enter the tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianFiniteSumSquaredNorm (twiceBound subst_twiceBound hasMean subst_hasMean
  twice_mean_bound)
open GaussianRationalMetric (bounded qnormSq squaredTolerance subst_bounded subst_qnormSq
  subst_squaredTolerance)
open RationalArithmetic (add add_guard subst_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y W m k B T y w N x : PTm n} {f g : PTm 2}

def meanControl (f : PTm 2) (N x y w B T : PTm n) :=
  bounded y B T ⋎ (hasMean f N x w ⋏ twiceBound f N x (add (qnormSq y) (squaredTolerance B T)))

def meanAt (f g : PTm 2) (N x Y W m j B T : PTm n) :=
  let p := pairedPeak Y m j
  lt p m ⟶ meanControl f N (inst2 g j x) (pairedValue Y p j) (pairedValue W p j) B T

def meanTests (f g : PTm 2) (N x Y W m k B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ meanAt f g (Syn.shift N) (Syn.shift x)
    (Syn.shift Y) (Syn.shift W) (Syn.shift m) (var 0) (Syn.shift B) (Syn.shift T))

ipra_subst meanControl [subst_bounded,subst_hasMean,subst_twiceBound,subst_add,
  subst_qnormSq,subst_squaredTolerance]
ipra_subst meanAt [subst_pairedPeak,subst_meanControl,subst_inst2,subst_pairedValue]
ipra_subst meanTests [Syn.shift_subst,Syn.subst_shift,subst_meanAt]

theorem control_of_mean (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] meanControl f N x y w B T) :
    Γ ⊢[PRAAx] controlled y w B T := by
  unfold meanControl at h
  ipra_rcases h as small | spec with [hn]
  · exact .orI₁ small
  · exact .orI₂ (twice_mean_bound hn (add_guard _ _) spec.andE₁ spec.andE₂)

theorem paired_of_means (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] meanTests f g N x Y W m k B T) :
    Γ ⊢[PRAAx] pairedTolerances Y W m k B T := by
  unfold pairedTolerances
  ipra_enter [hj] with [hn] using [subst_pairedAt]
  have test := h.allOpen.wk.impE hj
  unfold meanAt at test
  unfold pairedAt
  ipra_enter [hp] with [test,hn]
  exact control_of_mean hn (test.impE hp)

#print axioms control_of_mean
#print axioms paired_of_means

end LeanProofs.IPRA.Analysis.RationalColumnPeak
