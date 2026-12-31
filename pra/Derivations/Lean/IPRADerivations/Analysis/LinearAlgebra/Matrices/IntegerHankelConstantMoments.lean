import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelSampling
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra

/-! # Factoring a constant weight out of the sampled moments

The labels are pairs of a node and its observed weight. If the
observed weights are all v, the moment of order i is exactly v times
the pure power sum. This equality precedes integer rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.IntegerHankelGenerator

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMomentSamples (total term body body_at subst_term)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power subst_power power_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U v m j : PTm n}

def constantWeights (U m v : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  entry (sndT (Syn.shift U)) (var 0) ≐ Syn.shift v)

ipra_subst constantWeights [Syn.subst_shift,Syn.shift_subst]

theorem pure_term (A i : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 body j (pairT (pure A m) i) ≐ power (entry A j) i := by
  refine (body_at _ _ _).eqTrans ?_
  ipra_rw [pure_at A m j hj] using [subst_term]
  unfold term
  ipra_rw [fst_pair,snd_pair] using [subst_qmul,subst_power]
  exact qmul_one_right _ (power_canonical _ _)

theorem constant_term (A i : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] entry (sndT U) j ≐ v) :
    Γ ⊢[PRAAx] inst2 body j (pairT (labels A U m) i) ≐
      qmul v (inst2 body j (pairT (pure A m) i)) := by
  refine (body_at _ _ _).eqTrans ?_
  ipra_rw [label_at A U m j hj] using [subst_term]
  unfold term
  ipra_rw [fst_pair,snd_pair,e] using [subst_qmul,subst_power]
  exact (qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (pure_term A i hj).eqSymm)

theorem constant_moment (A i : PTm n) (h : Γ ⊢[PRAAx] constantWeights U m v) :
    Γ ⊢[PRAAx] total (labels A U m) m i ≐ qmul v (total (pure A m) m i) := by
  refine Prf.eqTrans ?_ (sum_multiply body v m (pairT (pure A m) i))
  unfold total
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hj] with [h] using [subst_constantWeights,subst_pure,subst_labels]
  ipra_scope j sh Δ shifting [U,m,A,i,v]
  ipra_specialize h at j as e with [hj] using [constantWeights,subst_entry]
  exact (constant_term A' i' hj e).eqTrans (multiply_body_at _ _ _ _).eqSymm

#print axioms pure_term
#print axioms constant_term
#print axioms constant_moment

end LeanProofs.IPRA.Analysis.IntegerHankelGenerator
