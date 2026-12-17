import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowOrbit

/-! # Reference rows for the relation 1 + Xˢ + ⋯ + Xᵐˢ = 0 -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalRowLookup

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j : PTm n}

/-- Discard the last block of s powers, one coordinate per residue. -/
def refs (h s : PTm n) :=
  sequence (fstT (var 1) + rem (var 0) (sndT (var 1))) (h+s) (pairT h s)

ipra_subst refs [subst_sequence,subst_pairT]

theorem ref_at (hi : Γ ⊢[PRAAx] lt i (h+s)) :
    Γ ⊢[PRAAx] entry (refs h s) i ≐ h + rem i s := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,PTm.subst_add,subst_fstT,subst_sndT,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair h s,snd_pair h s] using [subst_ap2]

theorem ref_remainder (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i (h+s)) :
    Γ ⊢[PRAAx] rem (entry (refs h s) i) s ≐ rem i s :=
  (div_mod_unique_at (Common.pos_of_one_le hs)
    ((ref_at hi).eqTrans (congrAdd hm (.eqRefl _)))
    (div_mod_at (x := i) (Common.pos_of_one_le hs)).andE₂).andE₂

theorem ref_same (hi : Γ ⊢[PRAAx] lt i (h+s)) (hj : Γ ⊢[PRAAx] lt j (h+s))
    (e : Γ ⊢[PRAAx] rem i s ≐ rem j s) :
    Γ ⊢[PRAAx] entry (refs h s) i ≐ entry (refs h s) j :=
  (ref_at hi).eqTrans ((congrAdd (.eqRefl h) e).eqTrans (ref_at hj).eqSymm)

theorem ref_fixed (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i (h+s)) (high : Γ ⊢[PRAAx] le h i) :
    Γ ⊢[PRAAx] entry (refs h s) i ≐ i := by
  have e := eq_add_of_le high
  have small : Γ ⊢[PRAAx] lt (monus i h) s := by ipra_le! with [hi,e]
  have r := (div_mod_unique_at (Common.pos_of_one_le hs)
    (e.eqTrans (congrAdd hm (.eqRefl _))) small).andE₂
  exact (ref_at hi).eqTrans ((congrAdd (.eqRefl h) r).eqTrans e.eqSymm)

theorem ref_valid (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] representatives (refs h s) h s := by
  ipra_enter [hi] with [hs,hm] using [representatives,subst_entry,subst_refs]
  ipra_scope i sh _
  have e := ref_at hi
  have b := (div_mod_at (x := i) (Common.pos_of_one_le hs)).andE₂
  refine .andI ?_ (.andI ?_ (.impI (ref_fixed hs.wk hm.wk hi.wk .hyp0)))
  · ipra_le! with [e]
  · ipra_le! with [b,e]

#print axioms ref_valid
#print axioms ref_remainder

end LeanProofs.IPRA.Analysis.RationalCyclotomic
