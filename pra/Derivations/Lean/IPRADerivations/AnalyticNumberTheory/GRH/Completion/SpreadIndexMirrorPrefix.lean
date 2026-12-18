import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorGrid
import IPRADerivations.Foundations.SequenceIdentityExtension

/-! # Extend the conjugate dictionary across a real suffix

A genuine prefix address must be partnered inside that prefix.
Later addresses are fixed, including the extra decoder position which
repeats the last entry. This leaves only the original evaluations in
the scalar distance test. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length stores entry_congr stored_at subst_stores extendByIdentity subst_extendByIdentity
    extend_before extend_after)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open MetricTactics (distance_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F L P m u D i R j k T W : PTm n}

def matchedIndex (W D m i R k j : PTm n) :=
  lt (entry D j) k ⋏ distanceBounded (point (evaluation W m i (entry D j))) (evaluation W m i j) one R

def prefixPartners (F m P u i D R : PTm n) :=
  Fm.all (lt (var 0) (length (Syn.shift P)) ⟶
    matchedIndex (pool (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift u))
      (Syn.shift D) (Syn.shift m) (Syn.shift i) (Syn.shift R) (length (Syn.shift P)) (var 0))

def realAt (W m i j : PTm n) :=
  point (evaluation W m i j) ≐ evaluation W m i j

def realSuffix (W m i k : PTm n) :=
  Fm.all (le (Syn.shift k) (var 0) ⟶ lt (var 0) (fstT (Syn.shift W)) ⟶
    realAt (Syn.shift W) (Syn.shift m) (Syn.shift i) (var 0))

ipra_subst matchedIndex [subst_distanceBounded,subst_point,subst_evaluation,subst_entry]
ipra_subst prefixPartners [Syn.subst_shift,Syn.shift_subst,subst_matchedIndex,subst_pool]
ipra_subst realAt [subst_point,subst_evaluation]
ipra_subst realSuffix [Syn.subst_shift,Syn.shift_subst,subst_realAt]

theorem read_dictionary (D : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ (fstT W))) :
    Γ ⊢[PRAAx] get (redirect W D) j ≐ entry D j := by
  unfold get redirect
  ipra_rw [fst_pair (fstT W) D,snd_pair (fstT W) D]
  exact entry_congr (.eqRefl _) (Division.div_mod_of_lt (.eqRefl _) hj).andE₂

theorem evaluation_congr (W m i : PTm n) (e : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] evaluation W m i j ≐ evaluation W m i k :=
  target_congr _ _ (get_congr W e)

theorem prefix_read (F m u i : PTm n) (stored : Γ ⊢[PRAAx] stores L zero P)
    (h : Γ ⊢[PRAAx] le (length P) (length L)) (hj : Γ ⊢[PRAAx] lt j (length P)) :
    Γ ⊢[PRAAx] evaluation (pool F m L u) m i j ≐ evaluation (pool F m P u) m i j := by
  have r := (entry_congr (Γ := Γ) (.eqRefl L) (zero_add j).eqSymm).eqTrans (stored_at stored hj)
  unfold evaluation
  have p := pool_in_range F m P u j (lt_of_lt_of_le hj (le_succ_self _))
  have q := pool_in_range F m L u j (lt_of_lt_of_le hj (le_trans h (le_succ_self _)))
  ipra_rw [p,q,r] using [TerminalGeneratorProjection.subst_target,subst_samples]

theorem real_last (lo : Γ ⊢[PRAAx] lt k (length L))
    (h : Γ ⊢[PRAAx] realSuffix (pool F m L u) m i k) :
    Γ ⊢[PRAAx] realAt (pool F m L u) m i (length L) := by
  let z := pred (length L)
  have pos : Γ ⊢[PRAAx] length L ≐ succ z := Common.pos_of_one_le (le_trans (Common.one_le_succ _) lo)
  have hz : Γ ⊢[PRAAx] lt z (length L) := le_congr pos (.eqRefl _) (le_refl _)
  have hk := Common.le_of_lt_succ (lt_congr (.eqRefl _) pos lo)
  have hw := lt_congr (.eqRefl _) (pool_size F m L u).eqSymm hz
  ipra_specialize h at z as e with [hk,hw] using [realSuffix,subst_realAt]
  have r := boundary_entry L z pos
  have q := pool_in_range (Γ := Γ) F m L u (length L) (le_refl _)
  have p := pool_in_range F m L u z (lt_of_lt_of_le hz (le_succ_self _))
  unfold realAt evaluation at e ⊢
  ipra_rw [p] at e using [subst_point,TerminalGeneratorProjection.subst_target]
  ipra_rw [q,r] using [subst_point,TerminalGeneratorProjection.subst_target,subst_samples]
  exact e

private theorem extended_cell
    (size : Γ ⊢[PRAAx] length L ≐ T)
    (stored : Γ ⊢[PRAAx] stores L zero P)
    (lo : Γ ⊢[PRAAx] lt (length P) (length L))
    (h : Γ ⊢[PRAAx] realSuffix (pool F m L u) m i (length P))
    (p : Γ ⊢[PRAAx] prefixPartners F m P u i D R) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] lt j (succ (fstT (pool F m L u)))) :
    let W := pool F m L u
    let A := extendByIdentity D (length P) (succ T)
    Γ ⊢[PRAAx] distanceBounded (point (evaluation W m i (get (redirect W A) j)))
      (evaluation W m i j) one R := by
  intro W A
  have sz := pool_size (Γ := Γ) F m L u
  have hj' := lt_congr (.eqRefl _) (congrSucc (sz.eqTrans size)) hj
  have v := read_dictionary A hj
  ipra_cases (lt_or_le j (length P)) as [early,late] with [hj,hj',h,p,hR,sz,v,stored,lo]
  · ipra_specialize p at j as a with [early] using [prefixPartners,subst_matchedIndex,subst_pool]
    have e := evaluation_congr W m i (v.eqTrans (extend_before D hj' early))
    have read {y} (hy : _ ⊢[PRAAx] lt y (length P)) := prefix_read F m u i stored (le_of_lt lo) hy
    exact distance_congr (point_congr (e.eqTrans (read a.andE₁)).eqSymm) (read early).eqSymm
      (.eqRefl _) (.eqRefl _) a.andE₂
  · have e := evaluation_congr W m i (v.eqTrans (extend_after D hj' late))
    have real : le (length P) j :: Γ ⊢[PRAAx] realAt W m i j := by
      ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [l,last] with [h,lo,late,sz]
      · ipra_elim h at j with [late,l] using [realSuffix,subst_realAt]
      · ipra_rw [last.eqTrans sz] using [subst_realAt]
        exact real_last lo h
    exact distance_congr ((point_congr e).eqTrans real).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_refl hR)

theorem extended_partners
    (size : Γ ⊢[PRAAx] length L ≐ T)
    (stored : Γ ⊢[PRAAx] stores L zero P)
    (lo : Γ ⊢[PRAAx] lt (length P) (length L))
    (h : Γ ⊢[PRAAx] realSuffix (pool F m L u) m i (length P))
    (p : Γ ⊢[PRAAx] prefixPartners F m P u i D R) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] partnerDistances (pool F m L u) (extendByIdentity D (length P) (succ T)) m i R := by
  unfold partnerDistances
  ipra_enter [hj] with [size,stored,lo,h,p,hR] using [subst_stores,subst_prefixPartners,subst_realSuffix,
    subst_pool,subst_extendByIdentity,subst_length,subst_distanceBounded,subst_evaluation,subst_point,
    subst_get,subst_redirect]
  exact extended_cell size stored lo h p hR hj

#print axioms extended_partners
#print axioms prefix_read
#print axioms real_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
