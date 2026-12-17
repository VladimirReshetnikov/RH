import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegerTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTranslates

/-! # Traces on a rational summand preserved by an integer action

For a rational idempotent M the integral image construction supplies
integer matrices B and H with M H B = M and B M = B. If Q commutes
with M then tr(M Q) = tr(B Q H), so the trace has denominator one
whenever Q is integral. The projector can have arbitrary denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_trace)
open RationalLocalClearing (integralWeights)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalSupMetric (denominatorOf)
open private integral_of_den_one from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)} {M Q m p : PTm n}

/-- The integral image coordinates are unchanged by the idempotent. -/
theorem map_fixed (idem : Γ ⊢[PRAAx] idempotent M m) :
    Γ ⊢[PRAAx] matEq (matMul (map M m m) M (rank M m m) m m) (map M m m) (rank M m m) m := by
  have e := read (Γ := Γ) M m m
  refine matEq_trans (matMul_congr_left M _ m m (matEq_symm e)) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ idem) e)

theorem projected_trace_eq (idem : Γ ⊢[PRAAx] idempotent M m)
    (comm : Γ ⊢[PRAAx] matEq (matMul M Q m m m) (matMul Q M m m m) m m) :
    let r := rank M m m
    let B := map M m m
    let H := sectionOf M m m
    Γ ⊢[PRAAx] matTrace (matMul M Q m m m) m ≐ matTrace (matMul (matMul B Q r m m) H r m r) r := by
  intro r B H
  have proj := (selected (Γ := Γ) M m m).andE₂.andE₂.andE₂
  have fix := map_fixed idem
  have action := matEq_trans (matMul_assoc B Q M r m m m)
    (matEq_trans (matMul_congr_right B r m m (matEq_symm comm))
      (matEq_trans (matEq_symm (matMul_assoc B M Q r m m m))
        (matMul_congr_left Q r m m fix)))
  have expand := matEq_trans (matMul_congr_left Q m m m (matEq_symm proj))
    (matMul_assoc (matMul M H m m r) B Q m r m m)
  refine (matTrace_congr_matEq expand).eqTrans ((matTrace_mul_cyclic _ _ _ _).eqTrans ?_)
  exact matTrace_congr_matEq (matEq_trans (matEq_symm (matMul_assoc _ M H r m m r))
    (matMul_congr_left H r m r action))

theorem projected_trace (idem : Γ ⊢[PRAAx] idempotent M m)
    (comm : Γ ⊢[PRAAx] matEq (matMul M Q m m m) (matMul Q M m m m) m m)
    (int : Γ ⊢[PRAAx] integerRect Q m m) :
    Γ ⊢[PRAAx] denominatorOf (matTrace (matMul M Q m m m) m) ≐ one := by
  have h := selected (Γ := Γ) M m m
  exact (denominatorOf_congr (projected_trace_eq idem comm)).eqTrans
    (integer_trace (integer_mul (integer_mul h.andE₁ int) h.andE₂.andE₁))

private def traceBody (U : PTm 2) : PTm 2 :=
  let m := fstT (sndT (var 1))
  matTrace (matMul (fstT (var 1)) (inst2 U (var 0) (sndT (sndT (var 1)))) m m m) m

def traceWeights (U : PTm 2) (M m N x : PTm n) :=
  sequence (traceBody U) N (pairT M (pairT m x))

def integerActions (U : PTm 2) (M m N x : PTm n) :=
  let Q := inst2 U (var 0) (Syn.shift x)
  let B := Syn.shift M
  let s := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul B Q s s s) (matMul Q B s s s) s s ⋏ integerRect Q s s)

ipra_subst traceWeights [subst_sequence]
ipra_subst integerActions [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matEq,subst_matMul,subst_integerRect]

theorem traceWeights_at (U : PTm 2) (M m x : PTm n) {N i : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (traceWeights U M m N x) i ≐ matTrace (matMul M (inst2 U i x) m m m) m := by
  refine (sequence_decode _ hi).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT M (pairT m x)] (traceBody U) ≐ _
  simp only [traceBody,subst_matTrace,subst_matMul,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_matTrace,subst_matMul,subst_inst2]

theorem traceWeights_integral {U : PTm 2} {N x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (idem : Γ ⊢[PRAAx] idempotent M m) (actions : Γ ⊢[PRAAx] integerActions U M m N x) :
    Γ ⊢[PRAAx] integralWeights p (traceWeights U M m N x) N := by
  unfold integralWeights
  ipra_enter [hi] with [hp,idem] using [subst_prime,subst_idempotent,subst_traceWeights,
    subst_entry,RationalDeterminantPrimeIntegral.subst_integral]
  have a := actions.allOpen.wk.impE hi
  exact integral_of_den_one _ _ hp ((denominatorOf_congr (traceWeights_at U _ _ _ hi)).eqTrans
    (projected_trace idem a.andE₁ a.andE₂))

#print axioms projected_trace_eq
#print axioms projected_trace
#print axioms traceWeights_integral

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
