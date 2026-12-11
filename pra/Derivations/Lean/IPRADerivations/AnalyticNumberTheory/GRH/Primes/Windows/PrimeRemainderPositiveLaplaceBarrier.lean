import IPRADerivations.Foundations.BoundedSelection
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! A bounded search reads the least rational upper approximation to
`2*(a/b)^(-j/w)` at a prescribed denominator. The checked near power
bound puts the original positive remainder below this barrier. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrier

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared (pw_le_cancel)
open LeanProofs.IPRA.Foundations
open RationalValueBounds (positive_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def predicate : BoundedSyntax.BFm 2 :=
  .le (sndT (sndT (var 0))) (fstT (var 0)*pw (var 1) (fstT (sndT (var 0))))

private def verifier : PR 2 := BoundedSyntax.bitF predicate

private def accepted (x r : PTm n) : Fm PTm n :=
  le (sndT (sndT x)) (fstT x*pw r (fstT (sndT x)))

private theorem verifier_correct (x r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (ap2 verifier x r ≐ one) (accepted x r) := by
  have program := BoundedSyntax.program_correct (Γ := Γ) predicate ![x,r]
  have reflected := BoundedSyntax.bounded_reflection (Γ := Γ) predicate ![x,r]
  have bit : Γ ⊢[PRAAx] Fm.iff (ap2 verifier x r ≐ one) (BoundedSyntax.bit predicate ![x,r] ≐ one) :=
    .iffI (.impI (program.eqSymm.wk.eqTrans Prf.hyp0)) (.impI (program.wk.eqTrans Prf.hyp0))
  simpa [predicate,accepted,BoundedSyntax.formula,BoundedSyntax.BFm.le,le,pw] using bit.iffTrans reflected

private theorem verifier_bits (x : PTm n) : Γ ⊢[PRAAx] BoundedSelection.bits verifier x := by
  unfold BoundedSelection.bits
  apply Prf.allI
  have program := BoundedSyntax.program_correct (Γ := Γ.map Fm.shift) predicate ![Syn.shift x, var 0]
  ipra_rcases BoundedSyntax.bit_cases predicate ![Syn.shift x, var 0] as h0 | h1 with [program]
  · exact .orI₁ (program.eqTrans h0)
  · exact .orI₂ (program.eqTrans h1)

private def query (a b j w D : PTm n) : PTm n := pairT (pw a j) (pairT w (pw b j*pw (two*D) w))

/-- The least numerator on the user-selected rational denominator. -/
def barrier (a b j w D : PTm n) : PTm n := BoundedSelection.mu verifier (query a b j w D) (succ (two*D))

@[simp] theorem subst_barrier {m : ℕ} (σ : Fin n → PTm m) (a b j w D : PTm n) :
    Syn.subst σ (barrier a b j w D) =
      barrier (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ j) (Syn.subst σ w) (Syn.subst σ D) := by
  simp [barrier,query,pw,two,one]

private theorem query_spec (a b j w D r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (ap2 verifier (query a b j w D) r ≐ one)
      (le (pw b j*pw (two*D) w) (pw a j*pw r w)) := by
  have hs := snd_pair (Γ := Γ) (pw a j) (pairT w (pw b j*pw (two*D) w))
  have rhs : Γ ⊢[PRAAx] fstT (query a b j w D)*pw r (fstT (sndT (query a b j w D))) ≐ pw a j*pw r w :=
    congrMul (fst_pair _ _) (congrAp2 powF hs.fstE (.eqRefl r))
  exact (verifier_correct _ _).iffTrans (.iffI (.impI (le_congr hs.sndE.wk rhs.wk Prf.hyp0))
    (.impI (le_congr hs.sndE.eqSymm.wk rhs.eqSymm.wk Prf.hyp0)))

/-- The selected sample is an upper barrier and every preceding
numerator on the same rational grid lies strictly below the target. -/
theorem barrier_bounds (a b j w D : PTm n) (ha : Γ ⊢[PRAAx] le b a) :
    let r := barrier a b j w D
    Γ ⊢[PRAAx] le r (two*D) ⋏ le (pw b j*pw (two*D) w) (pw a j*pw r w) ⋏
      .all (lt (var 0) (Syn.shift r) ⟶
        lt (pw (Syn.shift a) (Syn.shift j)*pw (var 0) (Syn.shift w))
          (pw (Syn.shift b) (Syn.shift j)*pw (two*Syn.shift D) (Syn.shift w))) := by
  intro r
  let q := query a b j w D
  let K := succ (two*D)
  have top : Γ ⊢[PRAAx] le (pw b j*pw (two*D) w) (pw a j*pw (two*D) w) :=
    mul_le_mul_right (pw (two*D) w) (pw_le_pw j ha)
  have yes := (query_spec a b j w D (two*D)).iffMpr top
  have some : Γ ⊢[PRAAx] BoundedSelection.existsAccepted verifier q K := by
    apply Prf.exI (two*D)
    simpa only [BoundedSelection.existsAccepted,Fm.subst_and,Fm.subst_eq,subst_lt,subst_ap2,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero] using
      (.andI (le_refl K) yes : Γ ⊢[PRAAx] lt (two*D) K ⋏ (ap2 verifier q (two*D) ≐ one))
  have proof := BoundedSelection.least verifier q K (verifier_bits q) some
  have live : Γ ⊢[PRAAx] le r (two*D) := Order.le_of_lt_succ proof.andE₁
  have succeeds := (query_spec a b j w D r).iffMp proof.andE₂.andE₁
  refine .andI live (.andI succeeds ?_)
  ipra_enter [hi] using [two, one, pw, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  have before : (lt (var 0) (Syn.shift r) :: Γ.map Fm.shift) ⊢[PRAAx]
      ap2 verifier (query (Syn.shift a) (Syn.shift b) (Syn.shift j) (Syn.shift w) (Syn.shift D)) (var 0) ≐ zero := by
    simpa only [q, query, Syn.shift, subst_pairT, PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero, pw,
      subst_ap2] using Prf.impE proof.andE₂.andE₂.allOpen.wk hi
  ipra_rcases lt_or_le
      (pw (Syn.shift a) (Syn.shift j)*pw (var 0) (Syn.shift w))
      (pw (Syn.shift b) (Syn.shift j)*pw (two*Syn.shift D) (Syn.shift w))
      as hlt | hle with [before]
  · exact hlt
  · exact BoundedFormulas.clash _ before
      ((query_spec (Syn.shift a) (Syn.shift b) (Syn.shift j) (Syn.shift w) (Syn.shift D) (var 0)).iffMpr hle)

/-- A checked dyadic power inequality places the original positive
part below the computed rational barrier. -/
theorem original_remainder_below_barrier (a b j s D R Q : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (pw a j*pw R (succ s)) (pw b j*pw (two*Q) (succ s))) :
    Γ ⊢[PRAAx] le (R*D) (Q*barrier a b j (succ s) D) := by
  let w := succ s
  let r := barrier a b j w D
  have h1 := mul_le_mul_left (pw D w) h
  have h2 := mul_le_mul_left (pw Q w) (barrier_bounds a b j w D ha).andE₂.andE₁
  ipra_rw [pw_mul_bases two Q w] at h1
  ipra_rw [pw_mul_bases two D w] at h2
  have ord : Γ ⊢[PRAAx] le (pw (R*D) w*pw a j) (pw (Q*r) w*pw a j) := by
    ipra_rw [pw_mul_bases R D w, pw_mul_bases Q r w]
    dsimp only [r]
    ipra_le! with [h1, h2]
  exact pw_le_cancel (positive_cancel (pw_one_le (le_trans hb ha) j)
    (le_congr (mul_comm _ _) (mul_comm _ _) ord))

/-- The actual signed remainder lies below the barrier before taking
any positive part. This lets the finite density use its genuine
signed subtraction while retaining a nonnegative numerator. -/
theorem signed_remainder_below_barrier (a b j s D P N Q : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (pw a j*pw (monus P N) (succ s)) (pw b j*pw (two*Q) (succ s))) :
    Γ ⊢[PRAAx] le (D*P) (D*N+Q*barrier a b j (succ s) D) := by
  have gap := original_remainder_below_barrier a b j s D (monus P N) Q ha hb h
  have decomp := mul_le_mul_left D (Common.le_add_monus (Γ := Γ) P N)
  ipra_le! with [decomp, gap]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrier
