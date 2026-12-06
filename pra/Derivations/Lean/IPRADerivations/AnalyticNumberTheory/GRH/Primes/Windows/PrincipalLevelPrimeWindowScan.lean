import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPrimeWindows
import IPRADerivations.Foundations.LeastBoundedWitness
import IPRADerivations.Core.BinderTactics

/-! Compute a table of progression primes by bounded search once
existence in each original integer window has been proved. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelPrimeWindowScan

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (ExW lt_of_exists)
open LeanProofs.IPRA.Search (mu)
open PrimeRemainderPrincipalPrimeWindows (lower upper windowRow windowRows subst_lower subst_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def failure (p Q lo : PTm n) : PTm n :=
  monus one (ap1 primeCode p) + (monus one (eqb (rem p Q) one) + monus lo p)

private def test : PTm 2 := failure (var 0) (fstT (var 1)) (sndT (var 1))

ipra_subst failure [PTm.subst_monus, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
  subst_ap1, rem, subst_ap2, subst_eqb]

private theorem test_at (Q lo p : PTm n) :
    Γ ⊢[PRAAx] inst2 test p (pairT Q lo) ≐ failure p Q lo := by
  simp only [test, inst2, subst_failure, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (failure (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p, fst_pair Q lo, snd_pair Q lo]

/-- An original window contains a prime in the class one modulo Q. -/
def available (Q b W i : PTm n) : Fm PTm n :=
  .ex (windowRow (var 0) (Syn.shift Q) (Syn.shift b) (Syn.shift W) (Syn.shift i))

private def witness (Q b W i : PTm n) : Fm PTm n :=
  ExW test (succ (upper b W i)) (pairT Q (lower b W i))

private theorem witness_of_row (Q b W i p : PTm n) (row : Γ ⊢[PRAAx] windowRow p Q b W i) :
    Γ ⊢[PRAAx] witness Q b W i := by
  have fail : Γ ⊢[PRAAx] failure p Q (lower b W i) ≐ zero :=
    (congrAdd row.andE₁ (congrAdd (Common.eqb_compl_zero_of_eq row.andE₂.andE₁)
      row.andE₂.andE₂.andE₁)).eqTrans ((congrAdd (.eqRefl _) (zero_add zero)).eqTrans (zero_add zero))
  unfold witness ExW
  refine .exI p ?_
  simp only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_inst_shift, PTm.subst_zero]
  exact .andI (Order.lt_succ_of_le row.andE₂.andE₂.andE₂) ((test_at Q _ p).eqTrans fail)

ipra_subst witness [ExW, subst_lt, subst_inst2, subst_pairT, subst_lower, subst_upper, subst_up_shift', PTm.subst_succ]

private theorem witness_of_available (Q b W i : PTm n) (h : Γ ⊢[PRAAx] available Q b W i) :
    Γ ⊢[PRAAx] witness Q b W i := by
  refine .exE h ?_
  change _ ⊢[PRAAx] (witness Q b W i).subst (fun j => var j.succ)
  rw [subst_witness]
  exact witness_of_row (Syn.shift Q) (Syn.shift b) (Syn.shift W) (Syn.shift i) (var 0) Prf.hyp0

/-- Select the first valid prime in the original closed integer window. -/
def select (Q b W i : PTm n) : PTm n :=
  mu test (succ (upper b W i)) (pairT Q (lower b W i))

ipra_subst select [subst_ap2, subst_pairT, PTm.subst_succ, subst_lower, subst_upper]

theorem select_spec (Q b W i : PTm n) (h : Γ ⊢[PRAAx] available Q b W i) :
    Γ ⊢[PRAAx] windowRow (select Q b W i) Q b W i := by
  let p := select Q b W i
  have found := lt_of_exists (witness_of_available Q b W i h)
  have fail : Γ ⊢[PRAAx] failure p Q (lower b W i) ≐ zero :=
    (test_at Q _ p).eqSymm.eqTrans found.andE₂
  have tail := Common.add_eq_zero_right fail
  exact .andI (Common.add_eq_zero_left fail)
    (.andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left tail))
      (.andI (Common.add_eq_zero_right tail) (Order.le_of_lt_succ found.andE₁)))

/-- Read the common parameter of the table as the three original
window inputs. -/
def windowPrime : PTm 2 :=
  select (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (var 0)

def parameters (Q b W seed : PTm n) : PTm n := pairT Q (pairT b (pairT W seed))

ipra_subst parameters [subst_pairT]

private theorem inst_windowPrime (Q b W seed i : PTm n) :
    Γ ⊢[PRAAx] inst2 windowPrime i (parameters Q b W seed) ≐ select Q b W i := by
  simp only [windowPrime, parameters, inst2, subst_select, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) Q (pairT b (pairT W seed))
  have last := (congrSnd tail).eqTrans (snd_pair b (pairT W seed))
  ipra_congr (select (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair Q _, (congrFst tail).eqTrans (fst_pair b _), (congrFst last).eqTrans (fst_pair W seed), .eqRefl i]

/-- Carry a parameter independent of the progression and its window. -/
def seedTerm : PTm 1 := sndT (sndT (sndT (var 0)))

theorem seed_read (Q b W seed : PTm n) :
    Γ ⊢[PRAAx] inst1 seedTerm (parameters Q b W seed) ≐ seed := by
  simp only [seedTerm, inst1, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  have tail := snd_pair (Γ := Γ) Q (pairT b (pairT W seed))
  have last := (congrSnd tail).eqTrans (snd_pair b (pairT W seed))
  exact (congrSnd last).eqTrans (snd_pair W seed)

/-- The original universal supply statement needed by the computed
prime table. -/
def allAvailable (Q b W h : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift h) ⟶
    available (Syn.shift Q) (Syn.shift b) (Syn.shift W) (var 0))

theorem window_rows_of_availability (Q b W seed h : PTm n) (supply : Γ ⊢[PRAAx] allAvailable Q b W h) :
    Γ ⊢[PRAAx] windowRows windowPrime (parameters Q b W seed) Q b W h := by
  unfold windowRows
  ipra_enter [live]
  have found := select_spec (Syn.shift Q) (Syn.shift b) (Syn.shift W) (var 0) (supply.allOpen.wk.impE live)
  let Δ := le (var 0) (Syn.shift h) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] windowRow
    (inst2 windowPrime (var 0) (parameters (Syn.shift Q) (Syn.shift b) (Syn.shift W) (Syn.shift seed)))
    (Syn.shift Q) (Syn.shift b) (Syn.shift W) (var 0)
  have read := inst_windowPrime (Γ := Δ) (Syn.shift Q) (Syn.shift b) (Syn.shift W) (Syn.shift seed) (var 0)
  ipra_eqSubst
    (windowRow (var 0) (Syn.shift (Syn.shift Q)) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift W))
      (Syn.shift (var 0))) using (read.eqSymm), found
    [windowRow, parameters, subst_ap1, subst_le, subst_lower, subst_upper, rem, subst_ap2, one]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelPrimeWindowScan
