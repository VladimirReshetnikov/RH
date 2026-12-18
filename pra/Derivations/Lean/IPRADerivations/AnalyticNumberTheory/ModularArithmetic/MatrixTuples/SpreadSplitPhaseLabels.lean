import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseSamples

/-! # Labels of a pair of retained rows

Read in order of middle component, repeated copy and phase. Within
each pair the second modulus varies fastest. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension)

structure Labels (n : ℕ) where
  i : PTm n
  j : PTm n
  u : PTm n
  v : PTm n
  a : PTm n
  b : PTm n

namespace Labels

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f x : PTm n}

structure Valid (Γ : List (Fm PTm n)) (q p r k f : PTm n) (y : Labels n) : Prop where
  hi : Γ ⊢[PRAAx] lt y.i (Tuple.total q k f)
  hj : Γ ⊢[PRAAx] lt y.j (Tuple.total p k f)
  hu : Γ ⊢[PRAAx] lt y.u (tails q r k f)
  hv : Γ ⊢[PRAAx] lt y.v (tails p r k f)
  ha : Γ ⊢[PRAAx] lt y.a q
  hb : Γ ⊢[PRAAx] lt y.b p

def repeats (q p r k f : PTm n) := tails q r k f*tails p r k f
def length (q p r k f : PTm n) :=
  Tuple.total q k f*Tuple.total p k f*(repeats q p r k f*(q*p))

def index (y : Labels n) (q p r k f : PTm n) :=
  (y.i*Tuple.total p k f+y.j)*(repeats q p r k f*(q*p)) +
    ((y.u*tails p r k f+y.v)*(q*p)+(y.a*p+y.b))

def read (q p r k f x : PTm n) : Labels n :=
  let s := repeats q p r k f*(q*p)
  let m := quo x s
  let t := quo (rem x s) (q*p)
  let w := rem (rem x s) (q*p)
  ⟨quo m (Tuple.total p k f),rem m (Tuple.total p k f),
   quo t (tails p r k f),rem t (tails p r k f),quo w p,rem w p⟩

ipra_subst repeats [subst_tails]
ipra_subst length [Tuple.subst_total,subst_repeats]

private theorem split {x m l : PTm n} (hx : Γ ⊢[PRAAx] lt x (m*l)) :
    Γ ⊢[PRAAx] lt (quo x l) m ⋏ lt (rem x l) l ⋏ quo x l*l+rem x l ≐ x := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (lt_of_le_of_lt (zero_le _) hx))
  have dm := div_mod_at (x := x) pos
  exact .andI (Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hx))
    (.andI dm.andE₂ ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans dm.andE₁.eqSymm))

theorem valid (hx : Γ ⊢[PRAAx] lt x (length q p r k f)) :
    Valid Γ q p r k f (read q p r k f x) := by
  have m := split hx
  have s := split m.andE₂.andE₁
  have a := split m.andE₁
  have b := split s.andE₁
  have c := split s.andE₂.andE₁
  exact ⟨a.andE₁,a.andE₂.andE₁,b.andE₁,b.andE₂.andE₁,c.andE₁,c.andE₂.andE₁⟩

theorem index_read (hx : Γ ⊢[PRAAx] lt x (length q p r k f)) :
    Γ ⊢[PRAAx] (read q p r k f x).index q p r k f ≐ x := by
  have m := split hx
  have s := split m.andE₂.andE₁
  have a := split m.andE₁
  have b := split s.andE₁
  have c := split s.andE₂.andE₁
  have e := (congrAdd (congrMul b.andE₂.andE₂ (.eqRefl _)) c.andE₂.andE₂).eqTrans s.andE₂.andE₂
  exact (congrAdd (congrMul a.andE₂.andE₂ (.eqRefl _)) e).eqTrans m.andE₂.andE₂

#print axioms valid
#print axioms index_read

end Labels
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
