import IPRADerivations.Foundations.BoundedSelection
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds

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
  let y := Syn.shift x
  let r : PTm (n+1) := var 0
  have program := BoundedSyntax.program_correct (Γ := Γ.map Fm.shift) predicate ![y,r]
  exact .orE (BoundedSyntax.bit_cases predicate ![y,r])
    (.orI₁ (program.wk.eqTrans Prf.hyp0)) (.orI₂ (program.wk.eqTrans Prf.hyp0))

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
  let x := query a b j w D
  let A := pw a j
  let T := pw b j*pw (two*D) w
  have first : Γ ⊢[PRAAx] fstT x ≐ A := fst_pair _ _
  have exp : Γ ⊢[PRAAx] fstT (sndT x) ≐ w := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have last : Γ ⊢[PRAAx] sndT (sndT x) ≐ T := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have rhs : Γ ⊢[PRAAx] fstT x*pw r (fstT (sndT x)) ≐ A*pw r w :=
    congrMul first (congrAp2 powF exp (.eqRefl r))
  exact (verifier_correct _ _).iffTrans (.iffI (.impI (le_congr last.wk rhs.wk Prf.hyp0))
    (.impI (le_congr last.eqSymm.wk rhs.eqSymm.wk Prf.hyp0)))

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
  refine .andI live (.andI succeeds (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let q' := query (Syn.shift a) (Syn.shift b) (Syn.shift j) (Syn.shift w) (Syn.shift D)
  have before : Δ ⊢[PRAAx] ap2 verifier q' i ≐ zero := by
    simpa only [Δ,i,q,q',query,Syn.shift,subst_pairT,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,pw,subst_ap2] using
      (proof.andE₂.andE₂.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift r)))
  refine .orE (lt_or_le _ _) Prf.hyp0 ?_
  have good := (query_spec (Γ := Δ) (Syn.shift a) (Syn.shift b) (Syn.shift j) (Syn.shift w) (Syn.shift D) i).wk.iffMpr Prf.hyp0
  exact BoundedFormulas.clash _ before.wk good

/-- A checked dyadic power inequality places the original positive
part below the computed rational barrier. -/
theorem original_remainder_below_barrier (a b j s D R Q : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (pw a j*pw R (succ s)) (pw b j*pw (two*Q) (succ s))) :
    Γ ⊢[PRAAx] le (R*D) (Q*barrier a b j (succ s) D) := by
  let w := succ s
  let A := pw a j
  let B := pw b j
  let r := barrier a b j w D
  have receives := (barrier_bounds a b j w D ha).andE₂.andE₁
  have left : Γ ⊢[PRAAx] A*pw (R*D) w ≐ pw D w*(A*pw R w) :=
    (congrMul (.eqRefl _) (pw_mul_bases R D w)).eqTrans (by ipra_ring)
  have middle : Γ ⊢[PRAAx] pw D w*(B*pw (two*Q) w) ≐ pw Q w*(B*pw (two*D) w) :=
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_mul_bases two Q w))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] pw D w*(B*(pw two w*pw Q w)) ≐ pw Q w*(B*(pw two w*pw D w))).eqTrans
        (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_mul_bases two D w).eqSymm)))
  have right : Γ ⊢[PRAAx] pw Q w*(A*pw r w) ≐ A*pw (Q*r) w :=
    (by ipra_ring : Γ ⊢[PRAAx] pw Q w*(A*pw r w) ≐ A*(pw Q w*pw r w)).eqTrans
      (congrMul (.eqRefl _) (pw_mul_bases Q r w).eqSymm)
  have ordered : Γ ⊢[PRAAx] le (A*pw (R*D) w) (A*pw (Q*r) w) :=
    le_trans (le_congr left.eqSymm middle (mul_le_mul_left (pw D w) h))
      (le_congr (.eqRefl _) right (mul_le_mul_left (pw Q w) receives))
  exact pw_le_cancel (positive_cancel (pw_one_le (le_trans hb ha) j) ordered)

/-- The actual signed remainder lies below the barrier before taking
any positive part. This lets the finite density use its genuine
signed subtraction while retaining a nonnegative numerator. -/
theorem signed_remainder_below_barrier (a b j s D P N Q : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (pw a j*pw (monus P N) (succ s)) (pw b j*pw (two*Q) (succ s))) :
    Γ ⊢[PRAAx] le (D*P) (D*N+Q*barrier a b j (succ s) D) := by
  have gap := original_remainder_below_barrier a b j s D (monus P N) Q ha hb h
  have decomp := mul_le_mul_left D (Common.le_add_monus (Γ := Γ) P N)
  have read : Γ ⊢[PRAAx] D*(N+monus P N) ≐ D*N+monus P N*D :=
    (mul_add D N (monus P N)).eqTrans
    (congrAdd (.eqRefl _) (mul_comm D (monus P N)))
  exact le_trans (le_congr (.eqRefl _) read decomp) (add_le_add_left (D*N) gap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrier
