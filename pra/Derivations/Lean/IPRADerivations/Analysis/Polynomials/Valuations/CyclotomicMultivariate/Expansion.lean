import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Evaluation
import IPRADerivations.Analysis.Polynomials.Valuations.RepeatedSums
import IPRADerivations.Core.Division

/-!
# Repeating each polynomial and point for every exponent

Row M·k+z of the expanded list has the data of row k and
exponent z+1. The original exponent field can be arbitrary.
Repeating the rows multiplies the initial sum by exactly M.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N K M r L C B R k i z : PTm n}

private def body : PTm 2 :=
  let x := fstT (var (n := 2) 1)
  let M := sndT (var (n := 2) 1)
  let i := quo (var 0) M
  pairT (polynomial x i) (pairT (original x i) (succ (rem (var 0) M)))

def expand (D K M : PTm n) := sequence body (M*K) (pairT D M)
ipra_subst expand [subst_sequence]

def rows (p U m H D s d N K r L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    valid (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (polynomial (Syn.shift D) (var 0)) (original (Syn.shift D) (var 0))
      (Syn.shift s) (Syn.shift d) (Syn.shift N) (Syn.shift r) (Syn.shift L))
ipra_subst rows [subst_valid,subst_polynomial,subst_original,Syn.subst_shift,Syn.shift_subst]

theorem rows_at (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valid p U m H (polynomial D k) (original D k) s d N r L := by
  ipra_elim a at k with [hk] using [rows,subst_valid,subst_polynomial,subst_original]

private theorem decode (D : PTm n) (hi : Γ ⊢[PRAAx] lt i (M*K)) :
    let E := expand D K M
    Γ ⊢[PRAAx] polynomial E i ≐ polynomial D (quo i M) ⋏
      original E i ≐ original D (quo i M) ⋏ exponent E i ≐ succ (rem i M) := by
  have q : Γ ⊢[PRAAx] entry (expand D K M) i ≐
      pairT (polynomial D (quo i M)) (pairT (original D (quo i M)) (succ (rem i M))) := by
    refine (sequence_decode _ hi).eqTrans ?_
    ipra_eval [body,subst_polynomial,subst_original,quo,rem]
  dsimp only [polynomial,original,exponent]
  ipra_rw [q,snd_pair]
  exact .andI (fst_pair _ _) (.andI (fst_pair _ _) (snd_pair _ _))

theorem expanded_family (hM : Γ ⊢[PRAAx] le one M)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L) :
    Γ ⊢[PRAAx] family p U m H (expand D K M) s d N (M*K) M r L := by
  unfold family
  ipra_enter [hi] with [hM,a] using [subst_rows,subst_valid,subst_polynomial,subst_original,
    subst_exponent,subst_expand]
  ipra_scope i sh _
  have w := Common.pos_of_one_le hM
  have e := decode (sh D) hi
  refine .andI ?_ ?_
  · ipra_rw [e.andE₁,e.andE₂.andE₁] using [subst_valid]
    exact rows_at a (Division.quo_lt_of_lt_mul w hi)
  · have b := (div_mod_at (x := i) w).andE₂
    exact .andI (Common.one_le_of_pos (Common.pos_of_succ e.andE₂.andE₂))
      (le_trans (le_of_eq_add (e.andE₂.andE₂.eqSymm.eqTrans (add_zero _).eqSymm)) b)

theorem index_lt (hk : Γ ⊢[PRAAx] lt k K) (hz : Γ ⊢[PRAAx] lt z M) :
    Γ ⊢[PRAAx] lt (M*k+z) (M*K) := by
  ipra_le 𝔞 M * sl hk + sl hz

theorem expand_at (D : PTm n) (hk : Γ ⊢[PRAAx] lt k K) (hz : Γ ⊢[PRAAx] lt z M) :
    let E := expand D K M
    Γ ⊢[PRAAx] polynomial E (M*k+z) ≐ polynomial D k ⋏
      original E (M*k+z) ≐ original D k ⋏ exponent E (M*k+z) ≐ succ z := by
  have w := Common.pos_of_one_le (le_trans (Common.one_le_of_pos (Common.succ_pos z)) hz)
  have e := div_mod_unique_at w (.eqRefl (M*k+z)) hz
  have q := decode D (index_lt hk hz)
  dsimp only at q
  ipra_rw [e.andE₁,e.andE₂] at q using [subst_polynomial,subst_original,subst_exponent]
  exact q

private theorem repeated_cost (p U m H D s d : PTm n)
    (hk : Γ ⊢[PRAAx] lt k K) (hz : Γ ⊢[PRAAx] lt z M) :
    Γ ⊢[PRAAx] valEq (inst2 costs (M*k+z) (source p U m H (expand D K M) s d))
      (inst2 costs k (source p U m H D s d)) := by
  apply valEq_of_eq
  unfold source
  have e := expand_at D hk hz
  ipra_rw [old_cost,old_cost,e.andE₁,e.andE₂.andE₁] using [subst_cost]

theorem expanded_sum (p U m H D s d K M : PTm n) :
    Γ ⊢[PRAAx] valEq (initialSum p U m H (expand D K M) s d (M*K))
      (valNatMul M (initialSum p U m H D s d K)) := by
  apply valSum_repeated
  unfold valRepeated valCopies
  ipra_enter [hk,hz] using [subst_valEq,subst_inst2,subst_source,subst_expand]
  exact repeated_cost _ _ _ _ _ _ _ hk hz

#print axioms rows_at
#print axioms expanded_family
#print axioms index_lt
#print axioms expand_at
#print axioms expanded_sum

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
