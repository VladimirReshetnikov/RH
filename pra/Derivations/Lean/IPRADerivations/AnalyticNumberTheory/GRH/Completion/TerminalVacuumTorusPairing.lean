import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFrequencyPairing

/-! Generate the frequency vector of each actual torsion word using
the accepted additive pairing. A bounded search selects one of its
nonzero entries on every word other than the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusPairing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadFrequencyPairing (dot index inverse select subst_dot subst_index subst_inverse)
open TerminalVacuumTorusAverage (live)
open TerminalVacuumTorusCycles (trivialFrequencies)
open TerminalVacuumTorusDigits (first found digit_at_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P D z x : PTm n) := pairT (pairT P D) (pairT z x)
def digitBody : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

def column (B : PTm 2) : PTm 2 :=
  dot digitBody B (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

def frequency (B : PTm 2) (P D z j : PTm n) :=
  sequence (column B) D (pairT D (pairT (pairT P j) z))

def pivot (B : PTm 2) (P D z j : PTm n) :=
  index digitBody B D P (pairT P j) z

def frequencyBody (B : PTm 2) : PTm 2 :=
  frequency B (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0)

def pivotBody (B : PTm 2) : PTm 2 :=
  pivot B (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0)

ipra_subst data
ipra_subst frequency
ipra_subst pivot [subst_index]

theorem digit_at (P j i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT P j) ≐ digit P j i := by
  ipra_eval [digitBody,subst_digit]

theorem frequency_body_at (B : PTm 2) (P D z x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (frequencyBody B) j (data P D z x) ≐ frequency B P D z j := by
  ipra_eval [frequencyBody,data,subst_frequency]

theorem pivot_at (B : PTm 2) (P D z x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pivotBody B) j (data P D z x) ≐ pivot B P D z j := by
  ipra_eval [pivotBody,data,subst_pivot]

theorem frequency_at (B : PTm 2) (P D z j i : PTm n) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] entry (frequency B P D z j) i ≐ dot digitBody B D (pairT P j) (pairT i z) := by
  refine (sequence_decode (column B) hi).eqTrans ?_
  ipra_eval [column,subst_dot]

private theorem zero_dot (B : PTm 2) (P D z i : PTm n) :
    Γ ⊢[PRAAx] dot digitBody B D (pairT P zero) (pairT i z) ≐ zero := by
  unfold dot
  apply sum_zero_of_bounded
  ipra_enter [_index] using [ConciseIPRA.PTm.subst_zero]
  let S (s : PTm n) := Syn.shift s
  let j : PTm (n+1) := var 0
  refine (SpreadFrequencyPairing.body_at digitBody B j (pairT (S P) zero) (pairT (S i) (S z))).eqTrans ?_
  exact (congrMul ((digit_at (S P) zero j).eqTrans (digit_at_zero (S P) j)) (.eqRefl _)).eqTrans (zero_mul _)

theorem zero_frequency (B : PTm 2) (P D z x : PTm n) :
    Γ ⊢[PRAAx] trivialFrequencies P D (inst2 (frequencyBody B) zero (data P D z x)) := by
  unfold trivialFrequencies
  ipra_enter [hi] using [subst_data,rem,subst_entry]
  let S (s : PTm n) := Syn.shift s
  let i : PTm (n+1) := var 0
  let Δ := lt i (S D) :: Γ.map Fm.shift
  have body := frequency_body_at (Γ := Δ) B (S P) (S D) (S z) (S x) zero
  have read := (entry_congr body (.eqRefl i)).eqTrans (frequency_at B (S P) (S D) (S z) zero i hi)
  have zero := read.eqTrans (zero_dot B (S P) (S D) (S z) i)
  exact (congrAp2 remF zero (.eqRefl _)).eqTrans (rem_zero _)

private theorem live_word (B C : PTm 2) (P D z x j : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (accept : Γ ⊢[PRAAx] inverse B C D P z)
    (hj : Γ ⊢[PRAAx] lt (succ j) (pw P D)) :
    let v := inst2 (frequencyBody B) (succ j) (data P D z x)
    let k := inst2 (pivotBody B) (succ j) (data P D z x)
    Γ ⊢[PRAAx] lt k D ⋏ le one (rem (entry v k) P) := by
  intro v k
  let y := succ j
  let i := first P D y
  have nonzero : Γ ⊢[PRAAx] neg (y ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
  have marked := found P D y hP hj nonzero
  have digitRead := digit_at (Γ := Γ) P y i
  have residue := le_congr (.eqRefl _) (congrAp2 remF digitRead.eqSymm (.eqRefl _)) marked.andE₂
  have hit := SpreadFrequencyPairing.select digitBody B C D P (pairT P y) z i hP accept marked.andE₁ residue
  let k' := pivot B P D z y
  have eq : Γ ⊢[PRAAx] k ≐ k' := pivot_at B P D z x y
  have inside := lt_congr eq.eqSymm (.eqRefl _) hit.andE₁
  have freq : Γ ⊢[PRAAx] entry v k ≐ dot digitBody B D (pairT P y) (pairT k' z) :=
    (entry_congr (frequency_body_at B P D z x y) eq).eqTrans (frequency_at B P D z y k' hit.andE₁)
  exact .andI inside (le_congr (.eqRefl _) (congrAp2 remF freq.eqSymm (.eqRefl _)) hit.andE₂)

/-- On the full torsion quotient only its identity word is diagonal. -/
theorem nonzero_frequencies (B C : PTm 2) (P D z x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (accept : Γ ⊢[PRAAx] inverse B C D P z) :
    Γ ⊢[PRAAx] live (frequencyBody B) (pivotBody B) P D (pred (pw P D)) (data P D z x) := by
  unfold live
  ipra_enter [hj] with [hP,accept] using [subst_data,rem,subst_entry,subst_inverse,one,pw]
  let S (s : PTm n) := Syn.shift s
  let j : PTm (n+1) := var 0
  let Δ := lt j (pred (pw (S P) (S D))) :: Γ.map Fm.shift
  have pos : Δ ⊢[PRAAx] pw (S P) (S D) ≐ succ (pred (pw (S P) (S D))) :=
    Common.pos_of_one_le (pw_one_le hP (S D))
  have bounded : Δ ⊢[PRAAx] lt (succ j) (pw (S P) (S D)) :=
    lt_congr (.eqRefl _) pos.eqSymm (Order.succ_le_succ hj)
  exact live_word B C (S P) (S D) (S z) (S x) j hP accept bounded

#print axioms zero_frequency
#print axioms nonzero_frequencies

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusPairing
