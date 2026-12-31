import IPRADerivations.Algebra.QuadraticRectangleMod
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Foundations.FiniteSetCategory
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Bounded codes for rectangular quadratic matrices

Each cell occupies one base-K² digit in row-major order. The quotient
and remainder on division by K recover the two signed residues.
The decoder uses the row width N and works for any number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_range remainder_congr reduced_natural)
open LeanProofs.IPRA.Foundations.FiniteSetExponential
  (code_lt ev_curry rem_of_lt pair_lt pair_fst pair_snd pair_eta dg_lt evT entry_dB curry_ev)
open LeanProofs.IPRA.Foundations.FiniteSetCategory (code_congr dg_idx)
open LeanProofs.IPRA.Probability.ProductPower (dg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueArgs (K N w : PTm n) := pairT K (pairT N w)

ipra_subst residueArgs [subst_pairT]

private def digitEntry (A : QBody) (K x i j : PTm n) :=
  remainder (A.cell i j x).re K * K + remainder (A.cell i j x).im K

ipra_subst digitEntry [subst_remainder,cell,val,ZB.subst_val,subst_pairT]

private def digitTerm (A : QBody) : PTm 4 :=
  digitEntry A (var 1) (var 3) (quo (var 0) (var 2)) (rem (var 0) (var 2))

private def digitBody (A : QBody) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 2 (var 1))) (digitTerm A)

private theorem digit_body_read (A : QBody) (K N x t : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] rem (inst2 (digitBody A) t (residueArgs K N x)) (K*K) ≐
      digitEntry A K x (quo t N) (rem t N) := by
  let c := A.cell (quo t N) (rem t N) x
  have h := pair_lt (remainder_range c.re K hk) (remainder_range c.im K hk)
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_one_le (Common.one_le_mul K K hk hk)) h)
  refine (subst_pairVector_eq (Γ := Γ) (k := 2) (digitTerm A) t ![K,N,x]).eqTrans ?_
  simp only [digitTerm,subst_digitEntry,quo,rem,subst_ap2]
  exact .eqRefl _

private theorem digit_body_at (A : QBody) (K N x i j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (inst2 (digitBody A) (i*N+j) (residueArgs K N x)) (K*K) ≐ digitEntry A K x i j := by
  refine (digit_body_read A K N x (i*N+j) hk).eqTrans ?_
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  ipra_congr_app (digitEntry A) [.eqRefl K,.eqRefl x,pair_fst (i := i) pos hj,pair_snd (i := i) pos hj]

def packResidues (A : QBody) (K M N x : PTm n) :=
  Foundations.FiniteSetExponential.code (digitBody A) (M*N) (K*K) (residueArgs K N x)

ipra_subst packResidues [Foundations.FiniteSetExponential.code,subst_ap2,subst_pairT,subst_residueArgs]

private def residueBody : QT 5 :=
  let t := dg (var 2*var 2) (var 1*var 3+var 0) (var 4)
  ⟨ZT.ofNat (quo t (var 2)), ZT.ofNat (rem t (var 2))⟩

def residueMatrix : QBody := bundle (k := 3) residueBody

theorem residue_matrix_at (K N w i j : PTm n) :
    let t := dg (K*K) (i*N+j) w
    Γ ⊢[PRAAx] QT.eqFm (residueMatrix.cell i j (residueArgs K N w))
      ⟨ZT.ofNat (quo t K), ZT.ofNat (rem t K)⟩ := by
  have h := bundle_at (Γ := Γ) (k := 3) residueBody j ![i,K,N,w]
  simp only [residueBody,ZT.subst_ofNat,dg,quo,rem,pw,subst_ap2,PTm.subst_mul,PTm.subst_add] at h
  exact h

theorem pack_residues_at (A : QBody) (K M N x i j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] congr (A.cell i j x)
      (residueMatrix.cell i j (residueArgs K N (packResidues A K M N x))) K := by
  have hr := remainder_range (A.cell i j x).re K hk
  have hs := remainder_range (A.cell i j x).im K hk
  have d := (ev_curry (digitBody A) (Common.pos_of_one_le (Common.one_le_mul K K hk hk))
    (pair_lt hi hj) (residueArgs K N x)).eqTrans (digit_body_at A K N x i j hk hj)
  have pos := Common.pos_of_one_le hk
  have u := (congrAp2 quoF d (.eqRefl K)).eqTrans (pair_fst pos hs)
  have v := (congrAp2 remF d (.eqRefl K)).eqTrans (pair_snd pos hs)
  have e := residue_matrix_at (Γ := Γ) K N (packResidues A K M N x) i j
  refine congr_symm (.andI ?_ ?_)
  · exact (remainder_congr hk (ZT.eq_trans e.andE₁ (ZT.ofNat_congr u))).eqTrans (reduced_natural _ _ hk hr)
  · exact (remainder_congr hk (ZT.eq_trans e.andE₂ (ZT.ofNat_congr v))).eqTrans (reduced_natural _ _ hk hs)

theorem pack_residues (A : QBody) (K M N x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (packResidues A K M N x) (pw K (M*N+M*N)) ⋏
      rectMod A residueMatrix K M N x (residueArgs K N (packResidues A K M N x)) := by
  refine .andI ?_ ?_
  · exact lt_congr (.eqRefl _) ((pw_mul_bases K K (M*N)).eqTrans (pw_add K (M*N) (M*N)).eqSymm)
      (code_lt (digitBody A) (Common.pos_of_one_le (Common.one_le_mul K K hk hk)) (M*N) (residueArgs K N x))
  · unfold rectMod
    ipra_enter [hi,hj] with [hk] using [subst_residueArgs,subst_packResidues]
    exact pack_residues_at A _ _ _ _ _ _ hk hi hj

/-- The packed code depends only on the residues in the specified rectangle. -/
theorem pack_residues_eq (A B : QBody) (K M N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (e : Γ ⊢[PRAAx] rectMod A B K M N x y) :
    Γ ⊢[PRAAx] packResidues A K M N x ≐ packResidues B K M N y := by
  refine code_congr (digitBody A) (digitBody B) ?_
  ipra_enter [ht] with [hk,e] using [subst_rectMod,subst_residueArgs]
  ipra_scope t sh Δ shifting [K,M,N,x,y]
  have s := Foundations.QuotientCoordinates.bounds M' N' t ht
  have r := rect_mod_at A B K' M' N' x' y' _ _ e s.andE₁ s.andE₂
  exact (digit_body_read A K' N' x' t hk).eqTrans
    ((congrAdd (congrMul r.andE₁ (.eqRefl K')) r.andE₂).eqTrans
      (digit_body_read B K' N' y' t hk).eqSymm)

private theorem residue_digit (K N w i j : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] digitEntry residueMatrix K (residueArgs K N w) i j ≐ dg (K*K) (i*N+j) w := by
  have d := dg_lt (Common.pos_of_one_le (Common.one_le_mul K K hk hk)) (i*N+j) w
  have s := Foundations.QuotientCoordinates.bounds K K _ d
  have e := residue_matrix_at (Γ := Γ) K N w i j
  have r := (remainder_congr hk e.andE₁).eqTrans (reduced_natural _ _ hk s.andE₁)
  have t := (remainder_congr hk e.andE₂).eqTrans (reduced_natural _ _ hk s.andE₂)
  exact (congrAdd (congrMul r (.eqRefl K)) t).eqTrans (pair_eta (Common.pos_of_one_le hk) _).eqSymm

/-- Every code in range is recovered by packing its decoded rectangle. -/
theorem pack_residue_matrix (K M N w : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hw : Γ ⊢[PRAAx] lt w (pw K (M*N+M*N))) :
    Γ ⊢[PRAAx] packResidues residueMatrix K M N (residueArgs K N w) ≐ w := by
  have size := (pw_add (Γ := Γ) K (M*N) (M*N)).eqTrans (pw_mul_bases K K (M*N)).eqSymm
  refine .eqTrans ?_ (curry_ev (Common.pos_of_one_le (Common.one_le_mul K K hk hk))
    (lt_congr (.eqRefl w) size hw))
  refine code_congr (digitBody residueMatrix) evT ?_
  ipra_enter [ht] with [hk] using [subst_pairT,subst_residueArgs]
  ipra_scope t sh Δ shifting [N,K,w]
  have hn := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ t) ht)
  have idx := pair_eta (Common.pos_of_one_le hn) t
  refine (digit_body_read residueMatrix K' N' (residueArgs K' N' w') t hk).eqTrans
    ((residue_digit K' N' w' _ _ hk).eqTrans ?_)
  exact (dg_idx idx.eqSymm).eqTrans
    (entry_dB (Common.pos_of_one_le (Common.one_le_mul K' K' hk hk)) t w').eqSymm

theorem pack_residues_iff (A B : QBody) (K M N x y : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (packResidues A K M N x ≐ packResidues B K M N y)
      (rectMod A B K M N x y) := by
  refine .iffI ?_ (.impI (pack_residues_eq A B K M N x y hk.wk .hyp0))
  ipra_enter [e] with [hk]
  refine rect_mod_trans A residueMatrix B _ _ _ _ _ _ (pack_residues A K M N x hk).andE₂
    (rect_mod_symm _ _ _ _ _ _ _ ?_)
  ipra_rw [e] using [subst_rectMod,subst_residueArgs]
  exact (pack_residues B K M N y hk).andE₂

#print axioms subst_residueArgs
#print axioms subst_packResidues
#print axioms residue_matrix_at
#print axioms pack_residues_at
#print axioms pack_residues
#print axioms pack_residues_eq
#print axioms pack_residues_iff
#print axioms pack_residue_matrix

end LeanProofs.IPRA.QBody
