import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowMarks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Foundations.MasterCertificate

/-! # Three row conditions at a product level

The first two marks use the same square matrix at p and q. The third
allows any number of rows at a further prime. The primes may coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (prime_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (drop subst_drop drop_zero drop_push)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (fixesRows subst_fixesRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeMarks : PTm 2 := fstT (drop (var 0) (var 1))

private def triple (a b c : PTm n) := pairT (succ two) (pairT a (pairT b (pairT c zero)))

def threeData (p q n₀ m h W J : PTm n) :=
  triple (pairT p (pairT m W)) (pairT q (pairT m W)) (pairT n₀ (pairT h J))

ipra_subst threeData [triple,subst_pairT]

private theorem read_three (a b c : PTm n) :
    let z := triple a b c
    let get := fun i => inst2 threeMarks i (sndT z)
    Γ ⊢[PRAAx] fstT z ≐ succ two ⋏ get zero ≐ a ⋏ get one ≐ b ⋏ get two ≐ c := by
  have get (i : PTm n) : Γ ⊢[PRAAx] inst2 threeMarks i (sndT (triple a b c)) ≐
      fstT (drop i (pairT a (pairT b (pairT c zero)))) := by
    refine (congrInst2 threeMarks (.eqRefl i) (snd_pair _ _)).eqTrans ?_
    simp only [threeMarks,inst2,subst_fstT,subst_drop,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact .eqRefl _
  refine .andI (fst_pair _ _) (.andI ((get zero).eqTrans ?_) (.andI ((get one).eqTrans ?_)
    ((get two).eqTrans ?_)))
  · exact (congrFst (drop_zero _)).eqTrans (fst_pair _ _)
  · exact (congrFst ((drop_push _ _ _).eqTrans (drop_zero _))).eqTrans (fst_pair _ _)
  exact (congrFst ((drop_push _ _ _).eqTrans
    ((drop_push _ _ _).eqTrans (drop_zero _)))).eqTrans (fst_pair _ _)

variable {p q n₀ m h W J i D γ t u y r : PTm n}

private theorem three_cases (hi : Γ ⊢[PRAAx] lt i (fstT (threeData p q n₀ m h W J))) :
    let v := inst2 threeMarks i (sndT (threeData p q n₀ m h W J))
    Γ ⊢[PRAAx] (v ≐ pairT p (pairT m W)) ⋎ (v ≐ pairT q (pairT m W)) ⋎
      (v ≐ pairT n₀ (pairT h J)) := by
  have a := read_three (Γ := Γ) (pairT p (pairT m W)) (pairT q (pairT m W)) (pairT n₀ (pairT h J))
  ipra_rcases Order.lt_succ_cases (lt_congr (.eqRefl _) a.andE₁ hi) as h2 | e with [a]
  · ipra_rcases Order.lt_succ_cases h2 as h1 | e with [a]
    · exact .orI₁ ((congrInst2 threeMarks (Order.eq_zero_of_lt_one h1) (.eqRefl _)).eqTrans a.andE₂.andE₁)
    exact .orI₂ (.orI₁ ((congrInst2 threeMarks e (.eqRefl _)).eqTrans a.andE₂.andE₂.andE₁))
  exact .orI₂ (.orI₂ ((congrInst2 threeMarks e (.eqRefl _)).eqTrans a.andE₂.andE₂.andE₂))

private theorem level_entry {K : PTm n} (e : Γ ⊢[PRAAx] y ≐ pairT p (pairT r W))
    (iw : Γ ⊢[PRAAx] integerRect W r m) (d : Γ ⊢[PRAAx] dvd p K) :
    Γ ⊢[PRAAx] prime (fstT y) ⟶ dvd (fstT y) K ⋏ integralRect (fstT y) (sndT (sndT y)) (fstT (sndT y)) m := by
  have head := (congrFst e).eqTrans (fst_pair _ _)
  have tail := (congrSnd e).eqTrans (snd_pair _ _)
  ipra_rw [head,tail,fst_pair r W,snd_pair r W] using [subst_prime,subst_dvd,subst_integralRect]
  exact .impI (.andI d.wk (integral_of_integer Prf.hyp0 iw.wk))

theorem three_level (iW : Γ ⊢[PRAAx] integerRect W m m) (iJ : Γ ⊢[PRAAx] integerRect J h m) :
    Γ ⊢[PRAAx] marksAtLevel threeMarks m (p*q*n₀) (threeData p q n₀ m h W J) := by
  unfold marksAtLevel
  ipra_enter [hi] with [iW,iJ] using [subst_integerRect,subst_inst2,subst_threeData,subst_prime,
    subst_dvd,subst_integralRect]
  ipra_rcases three_cases hi as ep | eq | en with [iW,iJ]
  · exact level_entry ep iW (dvd_of_multiple (mul_assoc _ _ _))
  · exact level_entry eq iW (dvd_of_multiple
      ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)))
  exact level_entry en iJ (dvd_of_multiple (mul_comm _ _))

private theorem rows_entry (L : PTm 2) (m D γ t u : PTm n)
    (e : Γ ⊢[PRAAx] y ≐ pairT p (pairT r W)) :
    Γ ⊢[PRAAx] Fm.iff
      (fixesRows (fstT y) one (sndT (sndT y)) (fstT (sndT y)) (changeAt L (fstT y) m D γ t u) m)
      (fixesRows p one W r (changeAt L p m D γ t u) m) := by
  have head := (congrFst e).eqTrans (fst_pair _ _)
  have tail := (congrSnd e).eqTrans (snd_pair _ _)
  ipra_rw [head,tail,fst_pair r W,snd_pair r W] using [Fm.iff,subst_fixesRows,subst_changeAt]
  exact .iffRefl _

private theorem read_mark {L : PTm 2} {z : PTm n}
    (f : Γ ⊢[PRAAx] rowMarks L threeMarks m D z γ t u) (hi : Γ ⊢[PRAAx] lt i (fstT z))
    (e : Γ ⊢[PRAAx] inst2 threeMarks i (sndT z) ≐ pairT p (pairT r W))
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] fixesRows p one W r (changeAt L p m D γ t u) m :=
  (rows_entry L m D γ t u e).iffMp (row_mark_at f hi
    (prime_congr ((congrFst e).eqTrans (fst_pair _ _)).eqSymm hp))

theorem three_rows (L : PTm 2) (m h W J D γ t u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime n₀) :
    Γ ⊢[PRAAx] Fm.iff (rowMarks L threeMarks m D (threeData p q n₀ m h W J) γ t u)
      (fixesRows p one W m (changeAt L p m D γ t u) m ⋏
       fixesRows q one W m (changeAt L q m D γ t u) m ⋏
       fixesRows n₀ one J h (changeAt L n₀ m D γ t u) m) := by
  refine .iffI ?_ ?_
  · ipra_enter [f] with [hp,hq,hn]
    ipra_rcases read_three (pairT p (pairT m W)) (pairT q (pairT m W)) (pairT n₀ (pairT h J))
      as ⟨len,ep,eq,en⟩
    exact .andI (read_mark f (lt_congr (.eqRefl _) len.eqSymm (by ipra_le!)) ep hp) (.andI
      (read_mark f (lt_congr (.eqRefl _) len.eqSymm (by ipra_le!)) eq hq)
      (read_mark f (lt_congr (.eqRefl _) len.eqSymm (le_refl _)) en hn))
  unfold rowMarks
  ipra_enter [f,hi,_hp] using [subst_inst2,subst_threeData,subst_prime,subst_fixesRows,subst_changeAt]
  ipra_rcases three_cases hi as ep | eq | en with [f]
  · exact (rows_entry L _ _ _ _ _ ep).iffMpr f.andE₁
  · exact (rows_entry L _ _ _ _ _ eq).iffMpr f.andE₂.andE₁
  exact (rows_entry L _ _ _ _ _ en).iffMpr f.andE₂.andE₂

#print axioms subst_threeData
#print axioms three_level
#print axioms three_rows

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
