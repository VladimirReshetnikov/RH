import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedPeak
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeakTolerance

/-! # Tests at significant complex samples

The test is automatic if the selected sample is within B/T of zero.
Otherwise the squared error must decrease up to an additive (B/T)².
The selected sample contains a largest real coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalMetric (bounded qnormSq squaredTolerance subst_bounded subst_qnormSq
  subst_squaredTolerance)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalDivision (multiply_rationalEq_congr)
open RationalEnergyComparison (cancel_add)
open RationalKroneckerProduct (kron_lt_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y W m k i j y w B T : PTm n}

def controlled (y w B T : PTm n) :=
  bounded y B T ⋎ rationalLE (add (qnormSq w) (qnormSq w))
    (add (qnormSq y) (squaredTolerance B T))

def pairedAt (Y W m j B T : PTm n) :=
  let p := pairedPeak Y m j
  lt p m ⟶ controlled (pairedValue Y p j) (pairedValue W p j) B T

def pairedTolerances (Y W m k B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ pairedAt (Syn.shift Y) (Syn.shift W)
    (Syn.shift m) (var 0) (Syn.shift B) (Syn.shift T))

ipra_subst controlled [subst_bounded,subst_rationalLE,subst_add,subst_qnormSq,subst_squaredTolerance]
ipra_subst pairedAt [subst_pairedPeak,subst_pairedValue,subst_controlled]
ipra_subst pairedTolerances [Syn.shift_subst,Syn.subst_shift,subst_pairedAt]

theorem paired_at (h : Γ ⊢[PRAAx] pairedTolerances Y W m k B T) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] pairedAt Y W m j B T := by
  ipra_elim h at j with [hj] using [pairedTolerances,subst_pairedAt]

theorem norm_congr (eq : Γ ⊢[PRAAx] matEq Y W (m*two) k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] qnormSq (pairedValue Y i j) ≐ qnormSq (pairedValue W i j) := by
  have re := matEq_at eq (kron_lt_mul (i₂ := zero) hi Common.one_le_two) hj
  have im := matEq_at eq (kron_lt_mul (i₂ := one) hi (le_refl two)) hj
  exact ipra_chain [paired_norm Y i j,add_congr (multiply_rationalEq_congr re re)
    (multiply_rationalEq_congr im im),← paired_norm W i j]

theorem bound_of_control (h : Γ ⊢[PRAAx] controlled y w B T)
    (e : Γ ⊢[PRAAx] qnormSq y ≐ qnormSq w) :
    Γ ⊢[PRAAx] bounded y B T := by
  unfold controlled at h
  ipra_rcases h as small | cap with [e]
  · exact small
  · exact cancel_add (rationalLE_congr (add_congr e.eqSymm e.eqSymm) (.eqRefl _) cap)

theorem paired_small (eq : Γ ⊢[PRAAx] matEq Y W (m*two) k)
    (h : Γ ⊢[PRAAx] pairedTolerances Y W m k B T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (pairedValue Y (pairedPeak Y m j) j) B T := by
  have hp := paired_peak_lt Y j hi
  exact bound_of_control ((paired_at h hj).impE hp) (norm_congr eq hp hj)

#print axioms paired_at
#print axioms norm_congr
#print axioms bound_of_control
#print axioms paired_small

end LeanProofs.IPRA.Analysis.RationalColumnPeak
