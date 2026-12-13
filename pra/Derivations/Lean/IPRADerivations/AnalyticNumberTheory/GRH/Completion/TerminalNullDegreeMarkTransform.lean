import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRationalOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkWeighted

/-! Weight an ascending rational buffer by the decoded monomial values.
For products it suffices to track the entries strictly below the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open RationalGaussianEmbedding (scalarZero embed subst_embed embed_zero)
open RationalGaussianRealPart (embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedEntry (P d U w i : PTm n) := qmul (weight d U w i) (embed (entry P i))
ipra_subst weightedEntry [subst_entry,subst_qmul,subst_embed,subst_weight]

def weightedEntries (P A N d U w : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶
    lt (var 0) (cutoff (Syn.shift d) (Syn.shift U)) ⟶
    weightedEntry (Syn.shift P) (Syn.shift d) (Syn.shift U) (Syn.shift w) (var 0) ≐
      entry (Syn.shift A) (var 0))
ipra_subst weightedEntries [Syn.shift_subst,Syn.subst_shift,subst_cutoff,subst_weightedEntry,subst_entry]

theorem weighted_entry (P A N d U w i : PTm n) (h : Γ ⊢[PRAAx] weightedEntries P A N d U w)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) (hc : Γ ⊢[PRAAx] lt i (cutoff d U)) :
    Γ ⊢[PRAAx] weightedEntry P d U w i ≐ entry A i := by
  ipra_elim h at i with [hi,hc] using [weightedEntries,subst_cutoff,subst_weightedEntry,subst_entry]

def transformBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  weightedEntry (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def transform (P N d U w : PTm n) :=
  sequence transformBody (succ N) (pairT (pairT P d) (pairT U w))
ipra_subst transform

theorem transform_at (P N d U w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (transform P N d U w) i ≐ weightedEntry P d U w i := by
  refine (sequence_decode transformBody hi).eqTrans ?_
  ipra_eval [transformBody,subst_weightedEntry]

theorem weighted_transform (P N d U w : PTm n) :
    Γ ⊢[PRAAx] weightedEntries P (transform P N d U w) N d U w := by
  unfold weightedEntries
  ipra_enter [hi,_hc] using [subst_cutoff,subst_weightedEntry,subst_entry,subst_transform]
  exact (transform_at _ _ _ _ _ _ hi).eqSymm

theorem weighted_entry_mul (P Q J K d U w i j : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport P J d U) (hb : Γ ⊢[PRAAx] rationalSupport Q K d U)
    (hi : Γ ⊢[PRAAx] lt i (succ J)) (hj : Γ ⊢[PRAAx] lt j (succ K))
    (h : Γ ⊢[PRAAx] lt (i+j) (cutoff d U)) :
    Γ ⊢[PRAAx] qmul (weight d U w (i+j)) (qmul (embed (entry P i)) (embed (entry Q j))) ≐
      qmul (weightedEntry P d U w i) (weightedEntry Q d U w j) := by
  refine Prf.eqTrans ?_ (qmul_shuffle (weight d U w i) (embed (entry P i))
    (weight d U w j) (embed (entry Q j))).eqSymm
  ipra_cases (eq_or_ne (entry P i) scalarZero) as [z,nz] with [ha,hb,h,hi,hj]
  · have zero := (qmul_congr ((embed_congr z).eqTrans embed_zero)
      (.eqRefl (embed (entry Q j)))).eqTrans (qmul_zero_left _)
    exact ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqTrans
      ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqSymm
  ipra_cases (eq_or_ne (entry Q j) scalarZero) as [v,nv] with [ha,hb,h,hi,hj,nz]
  · have zero := (qmul_congr (.eqRefl (embed (entry P i)))
      ((embed_congr v).eqTrans embed_zero)).eqTrans (qmul_zero_right _)
    exact ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqTrans
      ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqSymm
  exact qmul_congr (regular_monomial w d U i j
    (rational_at _ _ _ _ _ ha hi nz) (rational_at _ _ _ _ _ hb hj nv) h) (.eqRefl _)

#print axioms weighted_entry
#print axioms transform_at
#print axioms weighted_transform
#print axioms weighted_entry_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
