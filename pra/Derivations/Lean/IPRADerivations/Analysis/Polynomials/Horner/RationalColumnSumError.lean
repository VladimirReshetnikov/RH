import IPRADerivations.Analysis.Polynomials.Horner.RationalColumnSum
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # Evaluation error of sums of polynomial columns

Evaluate a whole column after adding its coefficients. Comparison is
with a separately computed sum, allowing a different approximation for
each term. The precision stays positive even for the empty sum. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H P N m z l y D i : PTm n} {f : PTm 2}

def sumPrecision (P D : PTm n) := succ P * D

def termsClose (f : PTm 2) (H P m z l y Q : PTm n) := Fm.all (lt (var 0) (Syn.shift P) ⟶
  distanceBounded (value (entry (entry (Syn.shift H) (var 0)) (Syn.shift l)) (Syn.shift m) (Syn.shift z))
    (inst2 f (var 0) (Syn.shift y)) one (Syn.shift Q))

ipra_subst sumPrecision
ipra_subst termsClose [Syn.shift_subst,Syn.subst_shift,subst_distanceBounded,subst_value,subst_entry,subst_inst2]

theorem sumPrecision_positive (P : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (sumPrecision P D) := Common.one_le_mul _ _ (Common.one_le_succ P) hd

theorem termsClose_at (h : Γ ⊢[PRAAx] termsClose f H P m z l y D) (hi : Γ ⊢[PRAAx] lt i P) :
    Γ ⊢[PRAAx] distanceBounded (value (entry (entry H i) l) m z) (inst2 f i y) one D := by
  ipra_elim h at i with [hi] using [termsClose,subst_distanceBounded,subst_value,subst_entry,subst_inst2]

theorem sum_error (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hl : Γ ⊢[PRAAx] lt l N) (h : Γ ⊢[PRAAx] termsClose f H P m z l y (sumPrecision P D)) :
    Γ ⊢[PRAAx] distanceBounded (value (entry (sumColumns H P N m) l) m z) (sum f P y) one D := by
  have hp := sumPrecision_positive P hd
  refine distance_congr (sumColumns_value H P z hm hl).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  refine distance_radius_mono _ _ (P*one) _ _ _ hp hd ?_ ?_
  · unfold sumPrecision
    ipra_rw [Common.mul_one_right,one_mul]
    exact mul_le_mul_right _ (le_succ_self _)
  · unfold row
    ipra_qsum_dist one (sumPrecision P D) [hi] with [hp,h] using [subst_sumPrecision,subst_termsClose]
    exact distance_congr (sumCell_at _ _ _ _ _).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (termsClose_at h hi)

#print axioms subst_sumPrecision
#print axioms subst_termsClose
#print axioms sumPrecision_positive
#print axioms termsClose_at
#print axioms sum_error

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
