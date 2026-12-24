import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DeletedDigit

/-! # Deleting multiples of p from one residue progression

The filtered sum uses a single divisibility test. When p divides N
nothing is deleted on unit residues. When p and N are coprime, the
deleted summand in each block descends to the preceding level. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.NaturalParameterSum (pack data read subst_data)
open LiftedResidue (carry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e a b p j : PTm n}

def filtered (N m c e a p j : PTm n) :=
  monus one (eqb (rem (a+j*N) p) zero) * linear N m c e a j
ipra_subst filtered [rem,subst_ap2,subst_linear]

def filterData (N m c e a p : PTm n) := pairT N (data m c e a p)
ipra_subst filterData [subst_pairT,subst_data]

def filterBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1)))
    (filtered (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0))

def unitSum (N m c e a p : PTm n) := ap2 (sumF filterBody) m (filterData N m c e a p)
ipra_subst unitSum [subst_ap2,subst_filterData]

theorem filter_at (N m c e a p j : PTm n) :
    Γ ⊢[PRAAx] inst2 filterBody j (filterData N m c e a p) ≐ filtered N m c e a p j := by
  have h := subst_pairVector_eq (Γ := Γ) (k := 5)
    (filtered (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)) j ![N,m,c,e,a,p]
  rw [subst_filtered (σ := ![j,N,m,c,e,a,p])] at h
  exact h

theorem linear_at (N m c e a j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pack linearBody) j (data N m c e a) ≐ linear N m c e a j := by
  simpa only [linearBody,subst_linear,Syn.subst_var,Matrix.cons_val] using
    read (Γ := Γ) linearBody N m c e a j

theorem delete (m c e : PTm n) (hd : Γ ⊢[PRAAx] dvd p (a+j*N)) :
    Γ ⊢[PRAAx] inst2 filterBody j (filterData N m c e a p) ≐ zero :=
  (filter_at _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_left
    ((congrMonus (.eqRefl one) (eqb_of_eq hd)).eqTrans monus_one_one))

theorem keep (m c e : PTm n) (hn : Γ ⊢[PRAAx] neg (dvd p (a+j*N))) :
    Γ ⊢[PRAAx] inst2 (pack linearBody) j (data N m c e a) ≐
      inst2 filterBody j (filterData N m c e a p) :=
  (linear_at _ _ _ _ _ _).eqTrans ((one_mul _).eqSymm.eqTrans
    ((congrMul ((congrMonus (.eqRefl one) (eqb_of_ne hn)).eqTrans monus_one_zero).eqSymm
      (.eqRefl _)).eqTrans (filter_at _ _ _ _ _ _ _).eqSymm))

theorem no_deletions (m c e : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] dvd p N) (ua : Γ ⊢[PRAAx] gcd a N ≐ one) :
    Γ ⊢[PRAAx] linearSum N m c e a m ≐ unitSum N m c e a p := by
  refine sum_congr_bounded (pack linearBody) filterBody (data N m c e a) (filterData N m c e a p) m ?_
  ipra_enter [_hj] with [hp,hd,ua] using [subst_data,subst_filterData,↓Gcd.subst_gcd,dvd,rem,subst_ap2]
  exact keep _ _ _ (DeletedDigit.avoids _ hp hd ua)

theorem descend (c e i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] linear N (p*m) c e (rem (p*b) N) (p*i+quo (p*b) N) ≐
      pw p e * linear N m c e b i := by
  have hn := le_trans (Common.one_le_succ b) hb
  have prod := Common.pos_of_one_le (Common.one_le_mul N m hn hm)
  have step : Γ ⊢[PRAAx] carry N (p*m) c (rem (p*b) N) (p*i+quo (p*b) N) ≐
      carry N m c b i := by
    refine Prf.eqTrans (congrAp2 quoF ?_ ?_)
      (Division.quo_mul_mul (x := (b+i*N)*c) prod (Common.pos_of_one_le hp))
    · ipra_lc 𝔞 c * natEq (DeletedDigit.selected p i hb)
    · ipra_ring
  have power := (congrAp2 powF (.eqRefl e) (DeletedDigit.selected p i hb)).eqTrans
    (pw_mul_bases p (b+i*N) e)
  exact (congrMul step power).eqTrans (by unfold linear; ipra_ring)

#print axioms subst_unitSum
#print axioms filter_at
#print axioms linear_at
#print axioms delete
#print axioms keep
#print axioms no_deletions
#print axioms descend

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
