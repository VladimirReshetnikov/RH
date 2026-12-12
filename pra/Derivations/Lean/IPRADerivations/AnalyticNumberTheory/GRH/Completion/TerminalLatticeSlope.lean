import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrimeValues

/-! The integrality test amounts to the last Newton slope. Minimize
vₚ(cᵢ)/(m−i) over nonzero lower coefficients, including the required
threshold itself as a fallback. Thus an empty support, and coefficients
vanishing below the degree shift, require no exceptional cases. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_scale_cancel)
open RationalArgmin (rationalLE rationalLE_congr selected selected_minimal)
open RationalArithmetic (select select_one select_zero)
open RationalIntegerNormalization (normalize)
open RationalPrimeValuation (nonzero value)
open RationalSupMetric (numeratorOf)
open TerminalIndexedHomogeneous (prices)
open TerminalIndexedValuation (pays subst_pays)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bit (C m j : PTm n) := Signum.sg (monus m j)*Signum.sg (zabs (numeratorOf (entry C j)))
def slope (p C m j : PTm n) := normalize (value p (entry C j)) (monus m j)
def fallback (a b : PTm n) := normalize (⟨b,a⟩ : ZT n) one
def score (p a b C m j : PTm n) :=
  select (bit C m j) (fallback a b) (slope p C m j)
def data (p a b C m : PTm n) := pairT p (pairT (pairT a b) (pairT C m))
def body : PTm 2 :=
  let x := sndT (var 1)
  score (fstT (var 1)) (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (var 0)

def worst (p a b C m : PTm n) :=
  selected (PTm.toPR body) m (data p a b C m)

def test (p a b C m : PTm n) :=
  let i := worst p a b C m
  lt i m ⟶ pays p (entry C i) a b (monus m i)

ipra_subst bit
ipra_subst slope
private theorem subst_pair {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    ZT.subst σ (⟨a,b⟩ : ZT n) = ⟨Syn.subst σ a,Syn.subst σ b⟩ := rfl

ipra_subst fallback [subst_pair]
ipra_subst score
ipra_subst data
ipra_subst worst
ipra_subst test [subst_pays,subst_worst,subst_entry]

private theorem read (p a b C m j : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value (PTm.toPR body) j (data p a b C m) ≐ score p a b C m j := by
  refine (toPR_eq (Γ := Γ) body ![j,data p a b C m]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 body j (data p a b C m) ≐ _
  ipra_eval [body,data]

private theorem hit (p a b C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (hn : Γ ⊢[PRAAx] nonzero (entry C j)) :
    Γ ⊢[PRAAx] score p a b C m j ≐ slope p C m j :=
  select_one _ _ _ ((congrMul (Totatives.sg_lt hj) (Common.sg_of_one_le hn)).eqTrans (one_mul _))

private theorem dominated (p a b C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (hn : Γ ⊢[PRAAx] nonzero (entry C j)) :
    Γ ⊢[PRAAx] rationalLE (score p a b C m (worst p a b C m)) (slope p C m j) :=
  rationalLE_congr (read p a b C m _) ((read p a b C m j).eqTrans (hit _ _ _ _ _ _ hj hn))
    (selected_minimal (PTm.toPR body) m j (data p a b C m) (le_of_lt hj))

private theorem from_fallback (X A : ZT n) (k : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rationalLE (normalize (-A) one) (normalize X k)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (X+ZT.ofNat k*A) := by
  have v := TerminalNewtonSecant.compare (-A) X one k (le_refl _) hk h
  ipra_zle zsl v

private theorem from_slope (X Y A : ZT n) (k d : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rationalLE (normalize Y d) (normalize X k))
    (e : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (Y+ZT.ofNat d*A)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (X+ZT.ofNat k*A) := by
  have v := TerminalNewtonSecant.compare Y X d k hd hk h
  apply zle_scale_cancel hd
  ipra_zle zsl v + 𝔞 k*zsl e

theorem propagate (p a b C m i j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] rationalLE (score p a b C m i) (slope p C m j))
    (e : Γ ⊢[PRAAx] lt i m ⟶ pays p (entry C i) a b (monus m i)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p (entry C j)+ZT.ofNat (monus m j)*(⟨a,b⟩ : ZT n)) := by
  have hk := Common.one_le_monus_of_lt _ _ hj
  ipra_cases (lt_or_le i m) as [hi,stop] with [hk,h,e]
  · ipra_cases (lt_or_le zero (zabs (numeratorOf (entry C i)))) as [hn,z] with [hk,h,e,hi]
    · have w := rationalLE_congr (hit p a b C m i hi hn) (.eqRefl _) h
      exact from_slope _ _ _ _ _ hk (Common.one_le_monus_of_lt _ _ hi) w ((e.impE hi).impE hn)
    · have t := (Common.congrSg (le_antisymm z (zero_le _))).eqTrans Signum.sg_zero
      have w : _ ⊢[PRAAx] score p a b C m i ≐ fallback a b :=
        select_zero _ _ _ (mul_eq_zero_of_right t)
      exact from_fallback (value p (entry C j)) (⟨a,b⟩ : ZT n) (monus m j) hk (rationalLE_congr w (.eqRefl _) h)
  · have w : _ ⊢[PRAAx] score p a b C m i ≐ fallback a b :=
      select_zero _ _ _ (mul_eq_zero_of_left (Totatives.sg_le stop))
    exact from_fallback (value p (entry C j)) (⟨a,b⟩ : ZT n) (monus m j) hk (rationalLE_congr w (.eqRefl _) h)

theorem criterion (p a b C m : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (prices p a b C m) (test p a b C m) := by
  refine .andI ?_ ?_
  · unfold test
    ipra_enter [h,hi]
    ipra_elim h at (worst p a b C m) with [hi] using [prices,subst_pays]
  · ipra_enter [h]
    unfold prices
    ipra_enter [hj] with [h] using [subst_test,subst_pays]
    unfold pays
    ipra_enter [hn] with [h,hj]
    ipra_scope j sh Δ shifting [p,a,b,C,m]
    exact propagate p' a' b' C' m' (worst p' a' b' C' m') j hj
      (dominated _ _ _ _ _ _ hj hn) h

open TerminalLatticeSpan (recurrence valuations)

def three (p F A U V m a b : PTm n) :=
  test p a b (recurrence F A m) m ⋏
    test p zero zero (recurrence F U m) m ⋏ test p zero zero (recurrence F V m) m

theorem three_iff (p F A U V m a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (valuations p F A U V m a b) (three p F A U V m a b) := by
  have x := criterion (Γ := Γ) p a b (recurrence F A m) m
  have y := criterion (Γ := Γ) p zero zero (recurrence F U m) m
  have z := criterion (Γ := Γ) p zero zero (recurrence F V m) m
  refine .andI ?_ ?_
  · ipra_enter [h] with [x,y,z]
    exact .andI (x.iffMp h.andE₁) (.andI (y.iffMp h.andE₂.andE₁) (z.iffMp h.andE₂.andE₂))
  · ipra_enter [h] with [x,y,z]
    exact .andI (x.iffMpr h.andE₁) (.andI (y.iffMpr h.andE₂.andE₁) (z.iffMpr h.andE₂.andE₂))

#print axioms criterion
#print axioms three_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope
