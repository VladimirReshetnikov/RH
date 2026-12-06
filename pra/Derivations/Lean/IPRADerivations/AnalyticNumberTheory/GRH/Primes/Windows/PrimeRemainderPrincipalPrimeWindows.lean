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
  have lo : Γ ⊢[PRAAx] le B (lower b W i) :=
    le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B (pw_one_le Common.one_le_two _))
  have e := mul_le_mul_right W (add_le_add₂ (mul_le_mul_left two hi) Common.one_le_two)
  have hi' := mul_le_mul_left B (le_trans (pw_le_pw_exp Common.one_le_two e) room)
  exact .andI lo (le_congr (.eqRefl _) (pw_succ b (num 10)).eqSymm hi')

/-- The logarithmic windows leave a nonempty gap between every two
ordered indices. Their integer endpoints therefore cannot share a prime. -/
theorem windows_disjoint (b W i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (hij : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx] lt (upper b W i) (lower b W j) := by
  have e : Γ ⊢[PRAAx] lt (two*i+one) (two*j) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hij)
  have sep := Order.mul_lt_mul_right hW e
  have factors := lt_of_lt_of_le (pw_two_lt_succ (Γ := Γ) ((two*i+one)*W))
    (pw_le_pw_exp Common.one_le_two sep)
  exact Order.mul_lt_mul_left (pw_one_le hb (num 10)) factors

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
  have collision := Pigeonhole.pigeonhole ranges
  have hi : Γ ⊢[PRAAx] le i h := le_trans (le_of_lt collision.andE₁) collision.andE₂.andE₁
  have hj := collision.andE₂.andE₁
  have row₀ : Γ ⊢[PRAAx] windowRow p₀ Q b W i := by
    ipra_elim rows at i with [hi] using [windowRows,windowRow,p₀,subst_inst2,subst_lower,subst_upper]
  have row₁ : Γ ⊢[PRAAx] windowRow p₁ Q b W j := by
    ipra_elim rows at j with [hj] using [windowRows,windowRow,p₁,subst_inst2,subst_lower,subst_upper]
  have sep := windows_disjoint b W i j hb hW collision.andE₁
  have ordered := lt_of_le_of_lt row₀.andE₂.andE₂.andE₂ (lt_of_lt_of_le sep row₁.andE₂.andE₂.andE₁)
  have win₀ := window_bounds b W h i hi room
  have win₁ := window_bounds b W h j hj room
  have lo := Common.mul_le_mul (le_trans win₀.andE₁ row₀.andE₂.andE₂.andE₁)
    (le_trans win₁.andE₁ row₁.andE₂.andE₂.andE₁)
  have hi' := Common.mul_le_mul (le_trans row₀.andE₂.andE₂.andE₂ win₀.andE₂)
    (le_trans row₁.andE₂.andE₂.andE₂ win₁.andE₂)
  have loRead : Γ ⊢[PRAAx] pw b (num 10)*pw b (num 10) ≐ pw b (num 20) :=
    (pw_add b (num 10) (num 10)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl b))
  have hiRead : Γ ⊢[PRAAx] pw b (num 11)*pw b (num 11) ≐ pw b (num 22) :=
    (pw_add b (num 11) (num 11)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl b))
  exact .andI collision.andE₂.andE₂ (.andI ordered
    (.andI (.andI row₀.andE₁ row₀.andE₂.andE₁) (.andI (.andI row₁.andE₁ row₁.andE₂.andE₁)
      (.andI (le_congr loRead (.eqRefl _) lo) (le_congr (.eqRefl _) hiRead hi')))))

/-- With the class count bounded by the tenth power of the physical
scale, all principal prime windows fit the selected weight base. -/
theorem selected_window_room (a h q N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (classBound : Γ ⊢[PRAAx] le h (pw a (num 10)))
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (conductor : Γ ⊢[PRAAx] le q N)
    (far : Γ ⊢[PRAAx] le (pw two (pw a two)) N) :
    Γ ⊢[PRAAx] le (pw two ((two*h+two)*pw a two)) (weightBase q N) := by
  let A := pw a (num 10)
  let W := pw a two
  let j := cutoffExponent N
  have B : Γ ⊢[PRAAx] le (two*h+two) (num 4*A) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (mul_le_mul_left two classBound)
      (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two (pw_one_le ha (num 10)))))
  have jBound : Γ ⊢[PRAAx] le W j := le_trans
    (le_of_pw_two_lt_succ (lt_of_le_of_lt far (lt_blog_all N))) (le_succ_self (blog N))
  have power : Γ ⊢[PRAAx] A*W ≐ pw W (num 6) :=
    (pw_add a (num 10) two).eqSymm.eqTrans
      ((congrAp2 powF (by ipra_ring) (.eqRefl a)).eqTrans (pw_pow a two (num 6)).eqSymm)
  have e : Γ ⊢[PRAAx] le ((two*h+two)*W) (baseExponent N) :=
    le_trans (le_congr (.eqRefl _) ((mul_assoc (num 4) A W).eqTrans (congrMul (.eqRefl _) power))
      (mul_le_mul_right W B)) (mul_le_mul_left (num 4) (pw_le_pw (num 6) jBound))
  exact le_trans (pw_le_pw_exp Common.one_le_two e) (weight_base_window q N hq hN conductor).andE₂.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrimeWindows
