import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialSum
import IPRADerivations.Core.InductTactics

/-! # Exact center of a sum of exponential polynomials

If every exponent vanishes at zero, the central value is the sum of the
amplitudes there, independently of the exponential cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (evaluate horner_canonical qzero subst_evaluate subst_qzero)
open GaussianRationalPolynomialExponential
  (scalarBody scalarSum scalar_sum_zero scalar_sum_succ subst_scalarSum)
open GaussianRationalReciprocal (power_succ)
open GaussianRationalSyntheticDivision
  (qone qone_canonical qadd_congr qmul_congr qmul_zero_right subst_qone)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_zero_point (K : PTm n) : Γ ⊢[PRAAx] scalarSum qzero K ≐ qone := by
  ipra_induct K using [subst_scalarSum,subst_qzero,subst_qone]
  · exact scalar_sum_zero qzero
  ipra_step [ih] using [subst_scalarSum,subst_qzero,subst_qone]
  refine (scalar_sum_succ qzero (var 0)).eqTrans
    ((qadd_congr ih ?_).eqTrans (qadd_zero_right qone qone_canonical))
  exact (qmul_congr (.eqRefl _) ((power_succ qzero (var 0)).eqTrans
    (qmul_zero_right _))).eqTrans (qmul_zero_right _)

def centered (f : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    evaluate (sndT (inst2 f (var 0) (Syn.shift x))) qzero ≐ qzero)

def central (f : PTm 2) (N x : PTm n) := sum (evaluate (fstT f) qzero) N x

ipra_subst centered [Syn.shift_subst,Syn.subst_shift,subst_evaluate,subst_sndT,subst_inst2,subst_qzero]
ipra_subst central

theorem centered_at (f : PTm 2) (N x i : PTm n)
    (hc : Γ ⊢[PRAAx] centered f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] evaluate (sndT (inst2 f i x)) qzero ≐ qzero := by
  ipra_elim hc at i with [hi] using [centered,subst_evaluate,subst_sndT,subst_inst2,subst_qzero]

theorem row_center (K u : PTm n) (hz : Γ ⊢[PRAAx] evaluate (sndT u) qzero ≐ qzero) :
    Γ ⊢[PRAAx] rowValue K u qzero ≐ evaluate (fstT u) qzero := by
  have he := (sum_index_congr scalarBody (.eqRefl (succ K)) hz).eqTrans (scalar_zero_point K)
  exact (qmul_congr (.eqRefl (evaluate (fstT u) qzero)) he).eqTrans
    (qmul_one_right _ (horner_canonical _ _ _))

private theorem central_at (f : PTm 2) (i x : PTm n) :
    inst2 (evaluate (fstT f) qzero) i x = evaluate (fstT (inst2 f i x)) qzero := by
  simp only [inst2,subst_evaluate,subst_fstT,subst_qzero]

theorem values_center (f : PTm 2) (K N x : PTm n) (hc : Γ ⊢[PRAAx] centered f N x) :
    Γ ⊢[PRAAx] values f K N x qzero ≐ central f N x := by
  ipra_qsum_congr [hi] with [hc] using [values,central,Syn.shift,subst_centered,subst_valueData,subst_qzero]
  ipra_scope i sh Δ
  rw [central_at]
  exact (body_at f (sh K) (sh x) qzero i).eqTrans
    (row_center (sh K) _ (centered_at f (sh N) (sh x) i hc hi))

#print axioms scalar_zero_point
#print axioms centered_at
#print axioms row_center
#print axioms values_center

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
