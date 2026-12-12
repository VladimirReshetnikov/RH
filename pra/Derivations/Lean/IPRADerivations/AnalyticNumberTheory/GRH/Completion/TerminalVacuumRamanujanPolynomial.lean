import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanSynthesis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicEvaluation

/-! The Ramanujan synthesis coefficients are stored in the same descending
Horner order as the native monic reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_length sequence_decode entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open TerminalVacuumCyclotomicPowers (generator subst_clock)
open TerminalVacuumRamanujanSynthesis (synthesis value synthesis_at value_at subst_numerator)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (f : PTm 2) : PTm 2 :=
  inst2 f (monus (fstT (var 1)) (var 0)) (sndT (var 1))

def polynomial (f : PTm 2) (N x : PTm n) := sequence (body f) (succ N) (pairT N x)

def traceData (P N x : PTm n) := pairT P (pairT N x)

def traceBody (f : PTm 2) : PTm 2 :=
  numerator f (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def tracePolynomial (f : PTm 2) (P N x : PTm n) := polynomial (traceBody f) (pred P) (traceData P N x)

ipra_subst polynomial [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence]
ipra_subst traceData
ipra_subst tracePolynomial [subst_polynomial,subst_traceData,PTm.subst_pred]

theorem polynomial_length (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] length (polynomial f N x) ≐ succ N := sequence_length _ _ _

theorem polynomial_at (f : PTm 2) (N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (polynomial f N x) i ≐ inst2 f (monus N i) x := by
  refine (sequence_decode (body f) hi).eqTrans ?_
  have read : inst2 (body f) i (pairT N x) =
      inst2 f (monus (fstT (pairT N x)) i) (sndT (pairT N x)) := by
    simp only [body,inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp [PTm.subst_monus,subst_fstT,subst_sndT,Syn.subst_var]
  rw [read]
  exact congrInst2 f (congrMonus (fst_pair N x) (.eqRefl i)) (snd_pair N x)

theorem coefficient_at (f : PTm 2) (N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] coefficient (polynomial f N x) N i ≐ inst2 f i x := by
  have inside := Order.lt_succ_of_le (Γ := Γ) (Common.monus_le_self N i)
  exact (polynomial_at f N x (monus N i) inside).eqTrans
    (congrInst2 f (Common.monus_monus_of_le (Order.le_of_lt_succ hi)) (.eqRefl x))

theorem trace_at (f : PTm 2) (P N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceBody f) i (traceData P N x) ≐ numerator f P i N x := by
  simp only [traceBody,inst2,subst_numerator,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold traceData
  have right := snd_pair (Γ := Γ) P (pairT N x)
  ipra_congr (numerator f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair P (pairT N x),.eqRefl i,right.fstE,right.sndE] using [subst_numerator]

/-- The folded trace synthesis is the actual power sum of the trace table. -/
theorem synthesis_read (f : PTm 2) (p P A N x : PTm n) :
    Γ ⊢[PRAAx] value (traceBody f) p P A P (traceData P N x) ≐ synthesis f p P A N x := by
  unfold value synthesis
  ipra_qsum_congr [_hi] using [TerminalVacuumRamanujanSynthesis.subst_data,subst_traceData]
  ipra_scope i sh Δ
  have left := value_at (Γ := Δ) (traceBody f) (sh p) (sh P) (sh A) (traceData (sh P) (sh N) (sh x)) i
  have right := synthesis_at (Γ := Δ) f (sh p) (sh P) (sh A) (sh N) (sh x) i
  exact left.eqTrans ((qmul_congr (trace_at f (sh P) (sh N) (sh x) i) (.eqRefl _)).eqTrans right.eqSymm)

/-- One uniform term radius controls Horner evaluation at the native
phase with the same precision as the literal increasing-power sum. -/
theorem observed_at (f : PTm 2) (N x p P A B t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (TerminalVacuumCyclotomicPowers.clock N t) p)
    (caps : Γ ⊢[PRAAx] summandsBounded f (succ N) x B one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (polynomial f N x) (generator p P (succ A)))
      (value f p P A (succ N) x) (succ N*B) (unit t) := by
  let C := polynomial f N x
  let z := generator p P (succ A)
  let a := TerminalVacuumCyclotomicEvaluation.observed C N p P (succ A)
  have boundedCoeffs : Γ ⊢[PRAAx] summandsBounded TerminalVacuumCyclotomicEvaluation.coeffBody
      (succ N) (pairT C N) B one := by
    unfold summandsBounded
    ipra_enter [hi] with [caps] using [C,subst_polynomial,subst_summandsBounded,
      GaussianRationalMetric.subst_bounded,one]
    ipra_scope i sh Δ
    have read := (TerminalVacuumCyclotomicEvaluation.coefficient_at (Γ := Δ) (polynomial f (sh N) (sh x)) (sh N) i).eqTrans
      (coefficient_at f (sh N) (sh x) i hi)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (summand_bound_at f (succ (sh N)) (sh x) (sh B) one i caps hi)
  have read : Γ ⊢[PRAAx] a ≐ value f p P A (succ N) x := by
    unfold a TerminalVacuumCyclotomicEvaluation.observed value
    ipra_qsum_congr [hi] using [C,subst_polynomial,TerminalVacuumCyclotomicEvaluation.subst_data,
      TerminalVacuumRamanujanSynthesis.subst_data]
    ipra_scope i sh Δ
    let C' := polynomial f (sh N) (sh x)
    have left := TerminalVacuumCyclotomicEvaluation.body_at (Γ := Δ) C' (sh N) (sh p) (sh P) (succ (sh A)) i
    have right := value_at (Γ := Δ) f (sh p) (sh P) (sh A) (sh x) i
    exact left.eqTrans ((qmul_congr (coefficient_at f (sh N) (sh x) i hi) (.eqRefl _)).eqTrans right.eqSymm)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (TerminalVacuumCyclotomicEvaluation.evaluate_distance C N p P (succ A) B t (polynomial_length f N x) hP late boundedCoeffs)

#print axioms observed_at
#print axioms synthesis_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanPolynomial
