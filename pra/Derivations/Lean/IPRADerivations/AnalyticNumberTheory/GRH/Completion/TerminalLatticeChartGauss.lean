import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartConvolution

/-! Finite Gauss lemma for a recurrence. An impulse through index m−1,
followed by a bounded loss of d digits over the stated finite interval,
forces the leading coefficient to have least valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalGaussianEmbedding (scalarZero)
open RationalPrimeValuation (value_multiply)
local notation "vp" => RationalPrimeValuation.value

def spanLength (m d : PTm n) := m + succ m*d + m

def impulse (b : PTm 2) (p m d x e : PTm n) :=
  nonzero (inst2 b e x) ⋏ Fm.all (le (var 0) (spanLength (Syn.shift m) (Syn.shift d)) ⟶
    nonzero (inst2 b (var 0) (Syn.shift x)) ⟶
      le (Syn.shift e) (var 0) ⋏
      zle (vp (Syn.shift p) (inst2 b (Syn.shift e) (Syn.shift x)))
        (vp (Syn.shift p) (inst2 b (var 0) (Syn.shift x))+ZT.ofNat (Syn.shift d)))

def annihilates (a b : PTm 2) (m d x : PTm n) :=
  Fm.all (le (var 0 + Syn.shift m) (spanLength (Syn.shift m) (Syn.shift d)) ⟶
    RationalFiniteSum.sum (piece a b) (succ (Syn.shift m)) (pairT (var 0) (Syn.shift x)) ≐ scalarZero)

ipra_subst spanLength
ipra_subst impulse [subst_zle,subst_nonzero,RationalPrimeValuation.subst_value,subst_inst2,
  subst_spanLength,Syn.subst_shift,Syn.shift_subst]
ipra_subst annihilates [RationalFiniteSum.subst_sum,subst_spanLength,Syn.subst_shift,Syn.shift_subst]

theorem chosen_impulse (b : PTm 2) (p m d x e : PTm n) (he : Γ ⊢[PRAAx] succ e ≐ m)
    (h : Γ ⊢[PRAAx] impulse b p m d x e) :
    let i := pick b p m two e x (spanLength m d)
    Γ ⊢[PRAAx] nonzero (inst2 b i x) ⋏ le e i ⋏ le (i+m) (spanLength m d) := by
  have em : Γ ⊢[PRAAx] le e m := le_congr (.eqRefl _) he (le_succ_self e)
  have en : Γ ⊢[PRAAx] le e (spanLength m d) :=
    le_trans em (le_trans (le_add_right _ _) (le_add_right _ _))
  have i := pick_ok b p m two e x _ en h.andE₁
  have u := h.andE₂
  ipra_specialize u at (pick b p m two e x (spanLength m d)) as r with [i.andE₁,i.andE₂]
    using [subst_zle,subst_nonzero,RationalPrimeValuation.subst_value,subst_inst2]
  have v := pick_min b p m two e x _ e en h.andE₁
  have w := tilt_window _ _ _ _ _ _ v r.andE₂
  exact .andI i.andE₂ (.andI r.andE₁ (add_le_add₂ (le_trans w (add_le_add₂ em (le_refl _))) (le_refl _)))

theorem shifted_impossible (a b : PTm 2) (p m d x j i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le j m) (hji : Γ ⊢[PRAAx] le j i)
    (ht : Γ ⊢[PRAAx] le (i+m) (spanLength m d))
    (ha : Γ ⊢[PRAAx] nonzero (inst2 a j x)) (hb : Γ ⊢[PRAAx] nonzero (inst2 b i x))
    (la : Γ ⊢[PRAAx] least a p m zero x m j)
    (lb : Γ ⊢[PRAAx] least b p m two x (spanLength m d) i)
    (ann : Γ ⊢[PRAAx] annihilates a b m d x) : Γ ⊢[PRAAx] Fm.bot := by
  let t := monus i j
  have e := (eq_add_of_le hji).eqTrans (add_comm _ _)
  have z : Γ ⊢[PRAAx] le (t+m) (spanLength m d) :=
    le_trans (add_le_add₂ (Common.monus_le_self _ _) (le_refl _)) ht
  ipra_specialize ann at t as h with [z] using [annihilates,RationalFiniteSum.subst_sum]
  ipra_rw [e] at hb
  ipra_rw [e] at lb
  refine impossible _ p j _ _ hp (by ipra_le sl hj) h ?_ (least_sole _ _ _ _ _ _ _ _ hp hj z ha hb la lb)
  ipra_rw [piece_at a b x t j]
  exact (value_multiply _ _ _ hp ha hb).andE₁

theorem gauss (a b : PTm 2) (p m d x e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] succ e ≐ m)
    (hm : Γ ⊢[PRAAx] nonzero (inst2 a m x))
    (h : Γ ⊢[PRAAx] impulse b p m d x e) (ann : Γ ⊢[PRAAx] annihilates a b m d x) :
    Γ ⊢[PRAAx] least a p m zero x m m := by
  have c := pick_ok a p m zero m x m (le_refl _) hm
  have l := least_pick (Γ := Γ) a p m zero m x m
  ipra_cases (lt_or_eq_of_le c.andE₁) as [hj,eq] with [hp,he,h,ann,c,l]
  · have u := chosen_impulse b p m d x e he h
    have r := Common.le_of_lt_succ (le_congr (.eqRefl _) he.eqSymm hj)
    exact (shifted_impossible _ _ _ _ _ _ _ _ hp (le_of_lt hj) (le_trans r u.andE₂.andE₁)
      u.andE₂.andE₂ c.andE₂ u.andE₁ l (least_pick _ _ _ _ _ _ _) ann).botE _
  · ipra_rw [eq] at l
    exact l

#print axioms chosen_impulse
#print axioms shifted_impossible
#print axioms gauss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
