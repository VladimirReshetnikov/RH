import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Core.EvalTactics

/-! # A finite frame code from coordinate buckets

Each digit is the quotient of one coordinate by the common bucket
width. A rectangular coordinate bound suffices for exact readback. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C : PTm 2} {N c e radix δ i j : PTm n}

def insideAt (C : PTm 2) (c e radix δ i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift e) ⟶
    lt (inst2 C (var 0) (pairT (Syn.shift i) (Syn.shift c))) (Syn.shift radix * Syn.shift δ))

def inside (C : PTm 2) (N c e radix δ : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    insideAt C (Syn.shift c) (Syn.shift e) (Syn.shift radix) (Syn.shift δ) (var 0))

def data (c e radix δ : PTm n) := pairT (pairT c e) (pairT radix δ)

def bucket (C : PTm 2) : PTm 2 :=
  quo (inst2 C (var 0) (fstT (var 1))) (sndT (var 1))

def frameCode (C : PTm 2) : PTm 2 :=
  let ce := fstT (var 1)
  let rd := sndT (var 1)
  packed (bucket C) (sndT ce) (pairT (pairT (var 0) (fstT ce)) (sndT rd)) (fstT rd)

ipra_subst insideAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst inside [Syn.subst_shift,Syn.shift_subst,subst_insideAt]
ipra_subst data

theorem inside_at (h : Γ ⊢[PRAAx] inside C N c e radix δ)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j e) :
    Γ ⊢[PRAAx] lt (inst2 C j (pairT i c)) (radix*δ) := by
  have at_i : Γ ⊢[PRAAx] insideAt C c e radix δ i := by
    ipra_elim h at i with [hi] using [inside,subst_insideAt]
  ipra_elim at_i at j with [hj] using [insideAt,subst_inst2]

theorem bucket_at (C : PTm 2) (i j c δ : PTm n) :
    Γ ⊢[PRAAx] inst2 (bucket C) j (pairT (pairT i c) δ) ≐ quo (inst2 C j (pairT i c)) δ := by
  ipra_eval [bucket,quo]
  exact congrAp2 quoF (congrInst2 C (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

theorem frameCode_at (C : PTm 2) (i c e radix δ : PTm n) :
    Γ ⊢[PRAAx] inst2 (frameCode C) i (data c e radix δ) ≐
      packed (bucket C) e (pairT (pairT i c) δ) radix := by
  ipra_eval [frameCode,data,subst_packed]

private theorem bucket_range (hδ : Γ ⊢[PRAAx] le one δ)
    (h : Γ ⊢[PRAAx] inside C N c e radix δ) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift e) ⟶
      lt (inst2 (bucket C) (var 0) (Syn.shift (pairT (pairT i c) δ))) (Syn.shift radix)) := by
  ipra_enter [hj] with [hδ,h,hi] using [subst_inside]
  refine lt_congr (bucket_at _ _ _ _ _).eqSymm (.eqRefl _) ?_
  exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le hδ)
    (lt_congr (.eqRefl _) (mul_comm _ _) (inside_at h hi hj))

theorem frame_lt (hδ : Γ ⊢[PRAAx] le one δ)
    (h : Γ ⊢[PRAAx] inside C N c e radix δ) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 (frameCode C) i (data c e radix δ)) (pw radix e) :=
  lt_congr (frameCode_at _ _ _ _ _ _).eqSymm (.eqRefl _) (packed_lt _ _ _ _ (bucket_range hδ h hi))

theorem frame_covers (hδ : Γ ⊢[PRAAx] le one δ) (h : Γ ⊢[PRAAx] inside C N c e radix δ) :
    Γ ⊢[PRAAx] covers (frameCode C) N (pw radix e) (data c e radix δ) := by
  unfold covers
  ipra_enter [hi] with [hδ,h] using [subst_inside,subst_data]
  exact frame_lt hδ h hi

theorem frame_digit (hδ : Γ ⊢[PRAAx] le one δ)
    (h : Γ ⊢[PRAAx] inside C N c e radix δ) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j e) :
    Γ ⊢[PRAAx] digit radix (inst2 (frameCode C) i (data c e radix δ)) j ≐
      quo (inst2 C j (pairT i c)) δ :=
  (congrAp2 remF (congrAp2 quoF (frameCode_at _ _ _ _ _ _) (.eqRefl _)) (.eqRefl _)).eqTrans
    ((packed_digit _ _ _ _ _ (bucket_range hδ h hi) hj).eqTrans (bucket_at _ _ _ _ _))

#print axioms frame_covers
#print axioms frame_digit

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
