import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelReducedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPrimeWindows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection

/-! The actual prime-window pigeonhole selection obtains its norm
from a uniformly reduced table of the same candidate primes. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelWindowNorm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open PrincipalLevelQuadraticForm (Form discriminant middle norm value)
open PrincipalLevelPositiveForm (trailingNat)
open PrincipalLevelReductionStep (State reduced valid)
open PrincipalLevelReducedKey (key middleOffset key_bound)
open PrincipalLevelReducedNorm (first second norm_of_equal_keys)
open PrimeRemainderPrincipalPrimeWindows (windowRows principal_pair)

variable {n k : ℕ} {Γ : List (Fm PTm n)}

private def mapForm (σ : Fin n → PTm k) (f : Form n) : Form k :=
  ⟨f.leading.subst σ, f.middleHalf.subst σ, f.trailing.subst σ⟩

private def mapState (σ : Fin n → PTm k) (s : State n) : State k :=
  ⟨Syn.subst σ s.a, mapForm σ s.form, s.x.subst σ, s.y.subst σ⟩

/-- Read all eleven primitive-recursive columns at a single index
and shared parameter. -/
def stateAt (s : State 2) (i x : PTm n) : State n := mapState ![i,x] s

private theorem subst_stateAt {k : ℕ} (σ : Fin n → PTm k) (s : State 2) (i x : PTm n) :
    mapState σ (stateAt s i x) = stateAt s (Syn.subst σ i) (Syn.subst σ x) := by
  have compose : (fun j => Syn.subst σ (![i,x] j)) = ![Syn.subst σ i, Syn.subst σ x] := by
    funext j
    fin_cases j <;> simp
  simp only [mapState,mapForm,stateAt,ZT.subst,Syn.subst_subst,compose]

private theorem subst_valid {k : ℕ} (σ : Fin n → PTm k) (D p : PTm n) (s : State n) :
    (valid D p s).subst σ = valid (Syn.subst σ D) (Syn.subst σ p) (mapState σ s) := by
  simp only [valid,Fm.subst_and,subst_le,ZT.subst_eq,ZT.subst_ofNat,discriminant,value,middle,
    ZT.subst_add,ZT.subst_mul,ZT.subst_sq,ZT.subst_natLit,PTm.subst_succ,PTm.subst_zero,mapState,mapForm]

private theorem subst_signed_le {k : ℕ} (σ : Fin n → PTm k) (a b : ZT n) :
    (zle a b).subst σ = zle (a.subst σ) (b.subst σ) := by
  simp only [zle,subst_le,PTm.subst_add,ZT.subst]

private theorem subst_reduced {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    (reduced s).subst σ = reduced (mapState σ s) := by
  have tr : Syn.subst σ (trailingNat s.form) = trailingNat (mapState σ s).form := by
    simp only [trailingNat,mapState,mapForm,ZT.subst,PTm.subst_monus]
  simp only [reduced,Fm.subst_and,subst_signed_le,subst_le,tr,ZT.subst_neg,ZT.subst_ofNat,
    ZT.subst_add,ZT.subst_natLit,middle,mapState,mapForm]

/-- At every live index the table contains a valid reduced form for
the same prime as the prime-window table. -/
def reducedRows (p : PTm 2) (s : State 2) (x D h : PTm n) : Fm PTm n :=
  Fm.all (le (var 0) (Syn.shift h) ⟶
    valid (Syn.shift D) (inst2 p (var 0) (Syn.shift x)) (stateAt s (var 0) (Syn.shift x)) ⋏
      reduced (stateAt s (var 0) (Syn.shift x)))

theorem reduced_row_at (p : PTm 2) (s : State 2) (x D h i : PTm n)
    (rows : Γ ⊢[PRAAx] reducedRows p s x D h) (hi : Γ ⊢[PRAAx] le i h) :
    Γ ⊢[PRAAx] valid D (inst2 p i x) (stateAt s i x) ⋏ reduced (stateAt s i x) := by
  ipra_elim rows at i with [hi] using [reducedRows,subst_valid,subst_reduced,subst_stateAt,subst_inst2]

private theorem subst_key {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    Syn.subst σ (key s) = key (mapState σ s) := by
  simp only [key,middleOffset,mapState,mapForm,ZT.subst,PTm.subst_add,PTm.subst_mul,PTm.subst_monus]

/-- Encode a reduced key as a total bounded label. At live indices
the reduction modulo (4D) leaves the key unchanged. -/
def label (D : PTm 1) (s : State 2) : PTm 2 :=
  rem (key s) ((two*two)*Syn.subst (fun _ => var 1) D)

private theorem label_at (D : PTm 1) (s : State 2) (i x : PTm n) :
    inst2 (label D s) i x = rem (key (stateAt s i x)) ((two*two)*inst1 D x) := by
  have unary : Syn.subst ![i,x] (Syn.subst (fun _ => var 1) D) = inst1 D x := by
    unfold inst1
    rw [Syn.subst_subst]
    congr 1
    funext j
    fin_cases j
    simp
  simp only [label,inst2,subst_ap2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_key,stateAt,unary]

private theorem label_pos (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (two*two)*D ≐ succ (pred ((two*two)*D)) :=
  Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two) hD)

private theorem shift_inst1 (D : PTm 1) (x : PTm n) :
    Syn.shift (inst1 D x) = inst1 D (Syn.shift x) := by
  unfold Syn.shift inst1
  rw [Syn.subst_subst]
  congr 1
  funext j
  fin_cases j
  rfl

theorem labels_range (D : PTm 1) (s : State 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) :
    Γ ⊢[PRAAx] Permutation.rangeAll (label D s) ((two*two)*inst1 D x) x := by
  refine .allI ?_
  have shifted : Γ.map Fm.shift ⊢[PRAAx] le one (inst1 D (Syn.shift x)) := by
    simpa only [shift_inst1] using Order.shift_one_le hD
  have hRange : Syn.shift ((two*two)*inst1 D x) = (two*two)*inst1 D (Syn.shift x) := by
    have split : Syn.shift ((two*two)*inst1 D x) = (two*two)*Syn.shift (inst1 D x) := by
      simp only [Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
    exact split.trans (congrArg ((two*two)*·) (shift_inst1 D x))
  rw [label_at,hRange]
  exact (LeanProofs.IPRA.div_mod_at (label_pos _ shifted)).andE₂

private theorem live_label (D : PTm 1) (p : PTm 2) (s : State 2) (x i : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (data : Γ ⊢[PRAAx] valid (inst1 D x) (inst2 p i x) (stateAt s i x) ⋏ reduced (stateAt s i x)) :
    Γ ⊢[PRAAx] inst2 (label D s) i x ≐ key (stateAt s i x) := by
  rw [label_at]
  exact rem_small (label_pos _ hD) (key_bound _ _ _ hD data.andE₁ data.andE₂)

/-- The very same bounded pair selection used by the original
principal prime windows returns two distinct primes with a
computed integral norm for their product. -/
theorem principal_pair_with_norm (D : PTm 1) (p : PTm 2) (s : State 2) (x Q b W : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (room : Γ ⊢[PRAAx] le (pw two ((two*((two*two)*inst1 D x)+two)*W)) b)
    (primes : Γ ⊢[PRAAx] windowRows p x Q b W ((two*two)*inst1 D x))
    (reduced : Γ ⊢[PRAAx] reducedRows p s x (inst1 D x) ((two*two)*inst1 D x)) :
    let H := (two*two)*inst1 D x
    let cls := label D s
    let i := Pigeonhole.phpI cls H x
    let j := Pigeonhole.phpJ cls H x
    let p₀ := inst2 p i x
    let p₁ := inst2 p j x
    let M := p₀*p₁
    let a := stateAt s i x
    let c := stateAt s j x
    Γ ⊢[PRAAx] lt p₀ p₁ ⋏
      (le one (ap1 primeCode p₀) ⋏ rem p₀ Q ≐ one) ⋏
      (le one (ap1 primeCode p₁) ⋏ rem p₁ Q ≐ one) ⋏
      le (pw b (num 20)) M ⋏ le M (pw b (num 22)) ⋏
      ZT.eq (norm (ZT.ofNat (inst1 D x)) (first a c) (second a c)) (ZT.ofNat M) := by
  intro H cls i j p₀ p₁ M a c
  have range := labels_range D s x hD
  have collision := Pigeonhole.pigeonhole range
  have pair := principal_pair p cls x Q b W H hb hW room range primes
  have hj : Γ ⊢[PRAAx] le j H := collision.andE₂.andE₁
  have hi : Γ ⊢[PRAAx] le i H := le_trans (le_of_lt collision.andE₁) hj
  have ar := reduced_row_at p s x (inst1 D x) H i reduced hi
  have cr := reduced_row_at p s x (inst1 D x) H j reduced hj
  have ai := live_label D p s x i hD ar
  have cj := live_label D p s x j hD cr
  have K := ai.eqSymm.eqTrans (collision.andE₂.andE₂.eqTrans cj)
  have normEq := norm_of_equal_keys (inst1 D x) p₀ p₁ a c hD ar.andE₁ ar.andE₂ cr.andE₁ cr.andE₂ K
  have checks := pair.andE₂
  exact .andI checks.andE₁ (.andI checks.andE₂.andE₁ (.andI checks.andE₂.andE₂.andE₁
    (.andI checks.andE₂.andE₂.andE₂.andE₁ (.andI checks.andE₂.andE₂.andE₂.andE₂ normEq))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelWindowNorm
