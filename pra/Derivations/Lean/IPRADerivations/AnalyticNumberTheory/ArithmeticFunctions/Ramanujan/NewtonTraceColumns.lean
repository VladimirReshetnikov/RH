import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceColumns
import IPRADerivations.Combinatorics.NewtonBernoulliLifts

/-! # The arithmetic progression in a column of the Newton trace

Among frequencies below K, the multiples of F are indexed by
j < ⌈K/F⌉. For N = d F the full column therefore sums exactly d
Newton coefficients, with the same signed weight at each multiple. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns

open_ipra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (beta subst_beta lifts subst_lifts lifts_zero lifts_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N d F : PTm n}

def betaBody (k : ℕ) : ZB :=
  let b : ZT 2 := beta (var 1) (num k) (var 0)
  ⟨b.pos,b.neg⟩

theorem beta_at (k : ℕ) (N i : PTm n) :
    (betaBody k).val i N = beta N (num k) i := by
  change (beta (var 1) (num k) (var 0) : ZT 2).subst ![i,N] = _
  simp only [subst_beta,Syn.subst_var,PTm.subst_num,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem hit {a b c : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a (b+c)) :
    Γ ⊢[PRAAx] ZT.eq a (b + ZT.ofNat one * c) := by ipra_zlc h

private theorem miss (b c : ZT n) :
    Γ ⊢[PRAAx] ZT.eq b (b + ZT.ofNat zero * c) := by ipra_lc

/-- The number of terms grows exactly when i itself is a multiple of F. -/
theorem lifts_step (N k i : PTm n) (hF : Γ ⊢[PRAAx] F ≐ succ (pred F)) :
    Γ ⊢[PRAAx] ZT.eq (lifts N k zero F (quo (succ i + pred F) F))
      (lifts N k zero F (quo (i + pred F) F) + ZT.ofNat (eqb (rem i F) zero) * beta N k i) := by
  have step := Totient.quo_step (j := i) hF
  have recu := lifts_succ (Γ := Γ) N k zero F (quo (i + pred F) F)
  ipra_rcases eq_or_ne (rem i F) zero as yes | no with [hF,step,recu]
  · have q := Totient.Multiples.quo_exact hF yes
    have mul := (div_mod_at (x := i) hF).andE₁.eqTrans
      ((congrAdd (.eqRefl _) yes).eqTrans (add_zero _))
    have idx := (zero_add _).eqTrans ((mul_comm _ _).eqTrans
      ((congrMul (.eqRefl F) q).eqTrans mul.eqSymm))
    have inc := step.eqTrans ((congrAdd (.eqRefl _) (eqb_of_eq yes)).eqTrans
      (succ_eq_add_one _).eqSymm)
    ipra_rw [idx] at recu using [subst_lifts,subst_beta,ZT.subst_eq,ZT.subst_add]
    ipra_rw [inc,eqb_of_eq yes] using [subst_lifts,subst_beta,ZT.subst_eq,
      ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
    exact hit recu
  · have inc := step.eqTrans ((congrAdd (.eqRefl _) (eqb_of_ne no)).eqTrans (add_zero _))
    ipra_rw [inc,eqb_of_ne no] using [subst_lifts,subst_beta,ZT.subst_eq,
      ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
    exact miss _ _

private theorem column_step (k : ℕ) (N d i : PTm n)
    (hF : Γ ⊢[PRAAx] le one (quo N d))
    (ih : Γ ⊢[PRAAx] ZT.eq ((rectangle (betaBody k)).colBody.sum i (pairT d N))
      (columnWeight N d * lifts N (num k) zero (quo N d) (quo (i + pred (quo N d)) (quo N d)))) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle (betaBody k)).colBody.sum (succ i) (pairT d N))
      (columnWeight N d * lifts N (num k) zero (quo N d)
        (quo (succ i + pred (quo N d)) (quo N d))) := by
  have c := cell_value (Γ := Γ) (betaBody k) N i d
  rw [beta_at] at c
  ipra_lc ZB.toZ_sum_succ (Γ := Γ) (rectangle (betaBody k)).colBody i (pairT d N) +
    ZT.toZ_eq ih + ZT.toZ_eq c - ZT.toZ Γ (columnWeight N d) *
      ZT.toZ_eq (lifts_step N (num k) i (Common.pos_of_one_le hF))

private theorem column_empty (k : ℕ) (hF : Γ ⊢[PRAAx] le one (quo N d)) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle (betaBody k)).colBody.sum zero (pairT d N))
      (columnWeight N d * lifts N (num k) zero (quo N d)
        (quo (zero + pred (quo N d)) (quo N d))) := by
  have pos := Common.pos_of_one_le hF
  have q : Γ ⊢[PRAAx] quo (zero + pred (quo N d)) (quo N d) ≐ zero :=
    Totient.quo_eq pos (r := pred (quo N d)) (by ipra_ring) (Totient.pred_lt pos)
  ipra_rw [q] using [ZB.subst_sum,subst_lifts,ZT.subst_eq,ZT.subst_mul,subst_columnWeight]
  apply ZT.derive
  rw [ZB.toZ_sum_zero,ZT.toZ_mul,ZT.toZ_eq (lifts_zero (Γ := Γ) N (num k) zero (quo N d))]
  simp

theorem column_prefix (k : ℕ) (K : PTm n) (hF : Γ ⊢[PRAAx] le one (quo N d)) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle (betaBody k)).colBody.sum K (pairT d N))
      (columnWeight N d * lifts N (num k) zero (quo N d)
        (quo (K + pred (quo N d)) (quo N d))) := by
  ipra_induct K (by trivial) using [ZB.subst_sum,subst_lifts,quo,subst_ap2]
  · exact column_empty k hF
  ipra_step [ih] with [hF] using [ZB.subst_sum,subst_lifts,subst_columnWeight,
    InductTactics.ztShift,ZT.subst_mul,quo,subst_ap2,PTm.subst_num]
  exact column_step k _ _ _ hF ih

theorem column_lifts (k : ℕ) (hF : Γ ⊢[PRAAx] le one (quo N d))
    (eq : Γ ⊢[PRAAx] N ≐ d * quo N d) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle (betaBody k)).cols.val d (pairT N N))
      (columnWeight N d * lifts N (num k) zero (quo N d) d) := by
  have pos := Common.pos_of_one_le hF
  have q : Γ ⊢[PRAAx] quo (N + pred (quo N d)) (quo N d) ≐ d :=
    Totient.quo_eq pos (r := pred (quo N d)) (by ipra_lc natEq eq) (Totient.pred_lt pos)
  have h := column_prefix k N hF
  ipra_rw [q] at h using [ZB.subst_sum,subst_lifts,ZT.subst_eq,ZT.subst_mul,subst_columnWeight]
  ipra_zlc (rectangle (betaBody k)).cols_val (Γ := Γ) d N N + h

#print axioms beta_at
#print axioms lifts_step
#print axioms column_prefix
#print axioms column_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns
