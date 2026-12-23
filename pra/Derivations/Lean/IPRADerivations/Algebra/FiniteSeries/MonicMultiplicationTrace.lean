import IPRADerivations.Algebra.FiniteSeries.MonicCompanionStep
import IPRADerivations.Algebra.FiniteSeries.SeparableCertificate
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly

/-! # The top coordinate of a derivative product is a trace

For a monic polynomial P of degree D, let gᵢ be diagonal entry i
of multiplication by Y in the power basis. The companion relation
expresses the top coordinate of Y·P′ as the sum of (i+1)(gᵢ−gᵢ₊₁)
over i < D−1 and Dg_{D−1}. Telescoping gives the trace, also when
the coefficient ring has zero divisors or P has multiple roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sum weighted consecutive differences, keeping the last endpoint. -/
theorem weighted_telescope_mod (f g : PTm 2) (q N x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x) + succ (var 0) * inst2 g (succ (var 0)) (Syn.shift y))
        (Syn.shift q) ≐ rem (succ (var 0) * inst2 g (var 0) (Syn.shift y)) (Syn.shift q)))
    (last : Γ ⊢[PRAAx] inst2 f N x ≐ succ N * inst2 g N y) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) (succ N) x) q ≐ rem (ap2 (sumF g) (succ N) y) q := by
  have partials : Γ ⊢[PRAAx] rem (ap2 (sumF f) N x + N * inst2 g N y) q ≐
      rem (ap2 (sumF g) N y) q := by
    ipra_induct_upto N using [subst_inst2,rem,subst_ap2]
    · ipra_rw [sum_zero f,sum_zero g,zero_mul,add_zero]
    · ipra_step [ih,hi] with [hq] using [subst_inst2,rem,subst_ap2]
      have h := step.allOpen.wk2.impE hi
      ipra_rw [sum_succ' f,sum_succ' g,add_assoc]
      refine (rem_add_congr (Common.pos_of_one_le hq) (.eqRefl _) h).eqTrans ?_
      refine (congrAp2 remF ((congrAdd (.eqRefl _) (succ_mul _ _)).eqTrans
        (add_assoc _ _ _).eqSymm) (.eqRefl _)).eqTrans ?_
      exact rem_add_congr (Common.pos_of_one_le hq) ih (.eqRefl _)
  ipra_rw [sum_succ' f,sum_succ' g,last,succ_mul]
  exact (congrAp2 remF (add_assoc _ _ _).eqSymm (.eqRefl _)).eqTrans
    (rem_add_congr (Common.pos_of_one_le hq) partials (.eqRefl _))

namespace MonicCoefficients

variable [Coefficients]

def multiplicationDiagonal : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let Y := fstT (sndT (var 1))
  entry (coeffMul (fstT a) (sndT a) (fstT b) (sndT b) Y (basis (fstT a) (sndT a) (var 0))) (var 0)

theorem multiplication_diagonal_at (q D R S Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 multiplicationDiagonal i (productData q D R S Y zero) ≐
      entry (coeffMul q D R S Y (basis q D i)) i := by
  ipra_eval [multiplicationDiagonal,productData,subst_entry,subst_coeffMul,subst_basis]

def monicMultiplicationTrace (q D R S Y : PTm n) :=
  rem (ap2 (sumF multiplicationDiagonal) D (productData q D R S Y zero)) q
omit [Coefficients] in
ipra_subst monicMultiplicationTrace [rem,subst_ap2,subst_productData]

private theorem last_diagonal (q D R S Y N : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] lt D N) :
    Γ ⊢[PRAAx] inst2 multiplicationRow (pred D) (crossData q D R S Y
      (derivativeSequence D (monicWordSeq q D R N)) (pred D)) ≐
      succ (pred D) * inst2 multiplicationDiagonal (pred D) (productData q D R S Y zero) := by
  have e := Common.pos_of_one_le hD
  have top := (entry_congr (.eqRefl (monicWordSeq q D R N)) e.eqSymm).eqTrans
    (monic_word_seq_top _ _ _ _ hN)
  ipra_rw [multiplication_row_at,multiplication_diagonal_at,
    derivative_sequence_at _ _ _ (Common.pred_lt e),top,Common.mul_one_right]

variable [MonicCoefficients] [CoordinateCoefficients]

private theorem diagonal_step (q D R S Y N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hN : Γ ⊢[PRAAx] lt D N) (hi : Γ ⊢[PRAAx] lt (succ i) D) :
    Γ ⊢[PRAAx] rem (inst2 multiplicationRow i (crossData q D R S Y
      (derivativeSequence D (monicWordSeq q D R N)) (pred D)) +
      succ i * inst2 multiplicationDiagonal (succ i) (productData q D R S Y zero)) q ≐
      rem (succ i * inst2 multiplicationDiagonal i (productData q D R S Y zero)) q := by
  have twoD : Γ ⊢[PRAAx] le two D := lt_of_le_of_lt (Common.one_le_succ i) hi
  have hD := le_trans Common.one_le_two twoD
  have low := lt_of_le_of_lt (le_succ_self i) hi
  have shift := (generator_times_basis q D R S i hq twoD hR low).eqTrans
    (generator_power _ _ _ _ _ hq twoD hR hi)
  have move := (coeff_mul_assoc_swap12 q D R S (basis q D one) Y (basis q D i) hq hD hR).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) shift)
  have lower : Γ ⊢[PRAAx] entry (monicWordSeq q D R N) (succ i) ≐ coef q R (succ i) :=
    monic_word_seq_low q D R N (succ i) (lt_of_lt_of_le hi (le_of_lt hN)) hi
  ipra_rw [multiplication_row_at,derivative_sequence_at _ _ _ low,lower,
    multiplication_diagonal_at _ _ _ _ _ (succ i),multiplication_diagonal_at _ _ _ _ _ i]
  have recStep := companion_step q D R S (coeffMul q D R S Y (basis q D i)) i hq hR hi
  refine Prf.eqTrans ?_ (rem_mul_congr (Common.pos_of_one_le (le_trans Common.one_le_two hq))
    (.eqRefl _) recStep)
  refine congrAp2 remF ?_ (.eqRefl _)
  ipra_rw [move] using [subst_entry]
  exact (congrAdd (mul_assoc _ _ _) (.eqRefl _)).eqTrans
    ((add_comm _ _).eqTrans (mul_add _ _ _).eqSymm)

theorem monic_multiplication_trace_of_length (q D R S Y N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hN : Γ ⊢[PRAAx] lt D N) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S Y (derivativeSequence D (monicWordSeq q D R N))) (pred D) ≐
      monicMultiplicationTrace q D R S Y := by
  have e := Common.pos_of_one_le hD
  have last := Common.pred_lt e
  unfold monicMultiplicationTrace
  refine (multiplication_row _ _ _ _ _ _ _ hq hD last).eqTrans ?_
  refine (congrAp2 remF (congrAp2 (sumF multiplicationRow) e (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (congrAp2 (sumF multiplicationDiagonal) e (.eqRefl _))
    (.eqRefl _)).eqSymm
  refine weighted_telescope_mod _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
    (last_diagonal _ _ _ _ _ _ hD hN)
  ipra_enter [hi] with [hq,hR,hN,last] using
    [subst_crossData,subst_derivativeSequence,subst_monicWordSeq,subst_productData,subst_inst2,rem,pw]
  exact diagonal_step _ _ _ _ _ _ _ hq hR hN (lt_of_le_of_lt hi last)

theorem monic_multiplication_trace (q D R S Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S Y
      (derivativeSequence D (monicWordSeq q D R (succ D)))) (pred D) ≐
      monicMultiplicationTrace q D R S Y :=
  monic_multiplication_trace_of_length _ _ _ _ _ _ hq hD hR (le_refl _)

#print axioms multiplication_diagonal_at
#print axioms monic_multiplication_trace_of_length
#print axioms monic_multiplication_trace

end MonicCoefficients

#print axioms weighted_telescope_mod

end LeanProofs.IPRA.Algebra.FiniteSeries
