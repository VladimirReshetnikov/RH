import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.ScaledSumOrder

/-! # Jordan totients by successive gcds

For each fixed dimension k, count the k-tuples in [0,N) whose entries
together with g have gcd one. Starting at g = N gives the Jordan
totient. The induction on dimension constructs a family of iPRA
derivations. Appending a free coordinate preserves primitivity. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the running gcd and the modulus from the parameter. -/
def step (f : PTm 2) : PTm 2 :=
  inst2 f (gcd (var 0) (fstT (var 1))) (sndT (var 1))

def body : ℕ → PTm 2
  | 0 => eqb (var 0) one
  | k+1 => ap2 (sumF (step (body k))) (var 1) (pairT (var 0) (var 1))

def count (k : ℕ) (N g : PTm n) := inst2 (body k) g N
def jordan (k : ℕ) (N : PTm n) := count k N N

ipra_subst count [subst_inst2]
ipra_subst jordan [subst_count]

theorem count_zero (N g : PTm n) : count 0 N g = eqb g one := by
  simp [count,body,inst2]

theorem count_succ (k : ℕ) (N g : PTm n) :
    count (k+1) N g = ap2 (sumF (step (body k))) N (pairT g N) := by
  simp [count,body,inst2]

theorem step_at (k : ℕ) (N g v : PTm n) :
    Γ ⊢[PRAAx] inst2 (step (body k)) v (pairT g N) ≐ count k N (gcd v g) := by
  change Γ ⊢[PRAAx] Syn.subst (![v,pairT g N] : Fin 2 → PTm n)
    (inst2 (body k) (gcd (var 0) (fstT (var 1))) (sndT (var 1))) ≐ _
  simp only [subst_inst2,Gcd.subst_gcd,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 _ (Gcd.congrGcd (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

theorem jordan_one (N : PTm n) : Γ ⊢[PRAAx] jordan 1 N ≐ phi N := by
  unfold jordan
  rw [count_succ 0]
  refine sum_congr_bounded _ totBody _ _ _ ?_
  ipra_enter [_hv]
  ipra_scope _ sh _
  rw [inst2_tot,← count_zero (sh N)]
  exact step_at _ _ _ _

private theorem keep_one (g v : PTm n) :
    Γ ⊢[PRAAx] le (eqb g one) (eqb (gcd v g) one) := by
  ipra_rcases eq_or_ne g one as h | h
  · have unit := (Gcd.congrGcd (.eqRefl v) h).eqTrans (coprime_one v)
    exact le_congr (.eqRefl _) (eqb_of_eq unit).eqSymm (Common.eqb_le_one _ _)
  · exact le_congr (eqb_of_ne h).eqSymm (.eqRefl _) (zero_le _)

/-- Every successful prefix permits any of the N last coordinates. -/
theorem grow (k : ℕ) : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (N g : PTm m),
    Δ ⊢[PRAAx] le (N * count k N g) (count (k+1) N g) := by
  induction k with
  | zero =>
    intro m Δ N g
    rw [count_succ 0]
    refine uniform_bound_le_sum _ ?_
    ipra_enter [_hv] using [subst_count]
    ipra_scope v sh Ω
    have h := step_at (Γ := Ω) 0 (sh N) (sh g) v
    rw [count_zero] at h ⊢
    exact le_congr (.eqRefl _) h.eqSymm (keep_one _ _)
  | succ k ih =>
    intro m Δ N g
    rw [count_succ (k+1),count_succ k]
    refine le_congr (.eqRefl _) (one_mul _)
      (sum_scaled_le_scaled _ _ N one N (pairT g N) (pairT g N) ?_)
    ipra_enter [_hv]
    ipra_scope v sh _
    exact le_congr (congrMul (.eqRefl _) (step_at k _ _ _).eqSymm)
      ((one_mul _).eqTrans (step_at (k+1) _ _ _)).eqSymm
      (ih (sh N) (gcd v (sh g)))

theorem box_bound (k : ℕ) : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (N g : PTm m),
    Δ ⊢[PRAAx] le (count k N g) (pw N (num k)) := by
  induction k with
  | zero =>
    intro m Δ N g
    rw [count_zero]
    exact le_congr (.eqRefl _) (pw_zero N).eqSymm (Common.eqb_le_one _ _)
  | succ k ih =>
    intro m Δ N g
    rw [count_succ]
    refine le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ N (num k)).eqSymm)
      (sum_le_uniform_bound _ ?_)
    ipra_enter [_hv]
    ipra_scope v sh _
    exact le_congr (step_at k _ _ _).eqSymm (.eqRefl _) (ih (sh N) (gcd v (sh g)))

theorem lower {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le N (jordan 2 N) := by
  have h := le_congr (.eqRefl _) (jordan_one N).eqSymm (phi_positive hN)
  exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left N h))
    (grow 1 N N)

/-- The first block of two coordinates admits at most N² choices. -/
theorem two_more (k : ℕ) (N : PTm n) :
    Γ ⊢[PRAAx] le (jordan 2 N * jordan k N) (jordan (k+2) N) := by
  have upper : Γ ⊢[PRAAx] le (jordan 2 N) (N*N) :=
    le_congr (.eqRefl _) ((pw_succ N one).eqTrans (congrMul (pw_one N) (.eqRefl N)))
      (box_bound 2 N N)
  have twice := le_trans (mul_le_mul_left N (grow (Δ := Γ) k N N)) (grow (k+1) N N)
  exact le_trans (mul_le_mul_right _ upper)
    (le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) twice)

theorem moment_bounds {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le N (jordan 2 N) ⋏
      le (jordan 2 N * jordan 2 N) (jordan 4 N) ⋏
      le (jordan 2 N * jordan 4 N) (jordan 6 N) :=
  .andI (lower hN) (.andI (two_more 2 N) (two_more 4 N))

#print axioms step_at
#print axioms jordan_one
#print axioms grow
#print axioms box_bound
#print axioms lower
#print axioms two_more
#print axioms moment_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.JordanTotient
