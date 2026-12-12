import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleSeparation
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Pigeonhole

/-! Disjoint integer windows for the principal level primes. The
finite class collision uses the original interval of weight powers. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrimeWindows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog le_of_pw_two_lt_succ lt_blog_all pw_two_lt_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)

open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent weightBase weight_base_window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lower (b W i : PTm n) : PTm n := pw b (num 10)*pw two (two*i*W)

def upper (b W i : PTm n) : PTm n := pw b (num 10)*pw two ((two*i+one)*W)

ipra_subst lower [pw, subst_ap2, PTm.subst_num, PTm.subst_mul]
ipra_subst upper [pw, subst_ap2, PTm.subst_num, PTm.subst_mul, PTm.subst_add]

theorem window_bounds (b W h i : PTm n)
    (hi : Γ ⊢[PRAAx] le i h)
    (room : Γ ⊢[PRAAx] le (pw two ((two*h+two)*W)) b) :
    Γ ⊢[PRAAx] le (pw b (num 10)) (lower b W i) ⋏ le (upper b W i) (pw b (num 11)) := by
  let B := pw b (num 10)
  have hstep := le_trans (pw_le_pw_exp Common.one_le_two
    (mul_le_mul_right W (by ipra_le! with [hi] : Γ ⊢[PRAAx] le (two * i + one) (two * h + two)))) room
  exact .andI (by ipra_le! with [mul_le_mul_left B (pw_one_le Common.one_le_two (two * i * W))] using [lower, B])
    (le_congr (.eqRefl _) (pw_succ b (num 10)).eqSymm (mul_le_mul_left B hstep))

/-- The logarithmic windows leave a nonempty gap between every two
ordered indices. Their integer endpoints therefore cannot share a prime. -/
theorem windows_disjoint (b W i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (hij : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx] lt (upper b W i) (lower b W j) := by
  have sep := Order.mul_lt_mul_right hW (by ipra_le! with [hij] : Γ ⊢[PRAAx] lt (two * i + one) (two * j))
  exact Order.mul_lt_mul_left (pw_one_le hb (num 10))
    (lt_of_lt_of_le (pw_two_lt_succ (Γ := Γ) ((two * i + one) * W)) (pw_le_pw_exp Common.one_le_two sep))

/-- A row carries the original primality test, progression and the
integer endpoints of its own window. -/
def windowRow (p Q b W i : PTm n) : Fm PTm n :=
  le one (ap1 primeCode p) ⋏ (rem p Q ≐ one) ⋏ le (lower b W i) p ⋏ le p (upper b W i)

def windowRows (p : PTm 2) (x Q b W h : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift h) ⟶
    windowRow (inst2 p (var 0) (Syn.shift x)) (Syn.shift Q) (Syn.shift b) (Syn.shift W) (var 0))

/-- Select two distinct principal level primes from a certified
window table and finite class labels. The class label is retained
for the norm certificate. -/
theorem principal_pair (p cls : PTm 2) (x Q b W h : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (room : Γ ⊢[PRAAx] le (pw two ((two*h+two)*W)) b)
    (ranges : Γ ⊢[PRAAx] Permutation.rangeAll cls h x)
    (rows : Γ ⊢[PRAAx] windowRows p x Q b W h) :
    let i := Pigeonhole.phpI cls h x
    let j := Pigeonhole.phpJ cls h x
    let p₀ := inst2 p i x
    let p₁ := inst2 p j x
    let M := p₀*p₁
    Γ ⊢[PRAAx] (inst2 cls i x ≐ inst2 cls j x) ⋏ lt p₀ p₁ ⋏
      (le one (ap1 primeCode p₀) ⋏ rem p₀ Q ≐ one) ⋏ (le one (ap1 primeCode p₁) ⋏ rem p₁ Q ≐ one) ⋏
      le (pw b (num 20)) M ⋏ le M (pw b (num 22)) := by
  intro i j p₀ p₁ M
  ipra_rcases Pigeonhole.pigeonhole ranges as ⟨hij, hj, hcls⟩
  have hi : Γ ⊢[PRAAx] le i h := by ipra_le! with [hij, hj]
  have row₀ : Γ ⊢[PRAAx] windowRow p₀ Q b W i := by
    ipra_elim rows at i with [hi] using [windowRows, windowRow, p₀, subst_inst2, subst_lower, subst_upper]
  have row₁ : Γ ⊢[PRAAx] windowRow p₁ Q b W j := by
    ipra_elim rows at j with [hj] using [windowRows, windowRow, p₁, subst_inst2, subst_lower, subst_upper]
  unfold windowRow at row₀ row₁
  ipra_rcases row₀ as ⟨pr₀, rem₀, lo₀, hi₀⟩
  ipra_rcases row₁ as ⟨pr₁, rem₁, lo₁, hi₁⟩
  ipra_rcases window_bounds b W h i hi room as ⟨wlo₀, whi₀⟩
  ipra_rcases window_bounds b W h j hj room as ⟨wlo₁, whi₁⟩
  have ordered := lt_of_le_of_lt hi₀ (lt_of_lt_of_le (windows_disjoint b W i j hb hW hij) lo₁)
  have lo := Common.mul_le_mul (le_trans wlo₀ lo₀) (le_trans wlo₁ lo₁)
  have hi' := Common.mul_le_mul (le_trans hi₀ whi₀) (le_trans hi₁ whi₁)
  exact .andI hcls (.andI ordered (.andI (.andI pr₀ rem₀) (.andI (.andI pr₁ rem₁)
    (.andI (le_congr (by ipra_pow_eq) (.eqRefl _) lo) (le_congr (.eqRefl _) (by ipra_pow_eq) hi')))))

/-- With the class count bounded by the tenth power of the physical
scale, all principal prime windows fit the selected weight base. -/
theorem selected_window_room (a h q N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (classBound : Γ ⊢[PRAAx] le h (pw a (num 10)))
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (conductor : Γ ⊢[PRAAx] le q N)
    (far : Γ ⊢[PRAAx] le (pw two (pw a two)) N) :
    Γ ⊢[PRAAx] le (pw two ((two*h+two)*pw a two)) (weightBase q N) := by
  let A := pw a (num 10)
  let W := pw a two
  have B : Γ ⊢[PRAAx] le (two * h + two) (num 4 * A) := by
    ipra_le! with [classBound, pw_one_le ha (num 10)] using [A]
  have jBound : Γ ⊢[PRAAx] le W (cutoffExponent N) :=
    le_trans (le_of_pw_two_lt_succ (lt_of_le_of_lt far (lt_blog_all N))) (le_succ_self (blog N))
  have e : Γ ⊢[PRAAx] le ((two * h + two) * W) (baseExponent N) :=
    le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right W B))
      (mul_le_mul_left (num 4) (pw_le_pw (num 6) jBound))
  exact le_trans (pw_le_pw_exp Common.one_le_two e) (weight_base_window q N hq hN conductor).andE₂.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrimeWindows
