import IPRADerivations.Foundations.FilteredRetraction
import IPRADerivations.Core.BoundedSums

/-! # Comparing filtered counts with independent encoding parameters

The tests, the encoding and the decoder may use four different
parameters. Packing the parameters into pairs lets the ordinary
filtered retraction lemma handle this case as well. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K L F G : PTm 2} {N M x y u v i : PTm n}

def retractsVia (K L F G : PTm 2) (N M x y u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    let j := inst2 F (var 0) (Syn.shift u)
    lt j (Syn.shift M) ⋏ neg (inst2 L j (Syn.shift y) ≐ zero) ⋏
      inst2 G j (Syn.shift v) ≐ var 0)

ipra_subst retractsVia [Syn.subst_shift,Syn.shift_subst]

theorem retractsVia_at (h : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let j := inst2 F i u
    Γ ⊢[PRAAx] lt j M ⋏ neg (inst2 L j y ≐ zero) ⋏ inst2 G j v ≐ i := by
  intro j
  ipra_elim h at i with [hi,a] using [retractsVia]

private def test (K : PTm 2) : PTm 2 := inst2 K (var 0) (fstT (var 1))
private def encode (F : PTm 2) : PTm 2 := inst2 F (var 0) (fstT (sndT (var 1)))
private def decode (G : PTm 2) : PTm 2 := inst2 G (var 0) (sndT (var 1))

private theorem test_at (K : PTm 2) (i x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (test K) i (pairT x u) ≐ inst2 K i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x u] (test K) ≐ _
  simp only [test,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

private theorem encode_at (F : PTm 2) (i x u b : PTm n) :
    Γ ⊢[PRAAx] inst2 (encode F) i (pairT x (pairT u b)) ≐ inst2 F i u := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x (pairT u b)] (encode F) ≐ _
  simp only [encode,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair,fst_pair] using [subst_inst2]

private theorem decode_at (G : PTm 2) (i x v : PTm n) :
    Γ ⊢[PRAAx] inst2 (decode G) i (pairT x v) ≐ inst2 G i v := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x v] (decode G) ≐ _
  simp only [decode,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (snd_pair _ _)

private theorem rank_test (K : PTm 2) (N x u : PTm n) :
    Γ ⊢[PRAAx] rank (test K) N (pairT x u) ≐ rank K N x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi]
  rw [inst2_sgB,inst2_sgB]
  exact Common.congrSg (test_at _ _ _ _)

theorem rank_le_via (h : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v) :
    Γ ⊢[PRAAx] le (rank K N x) (rank L M y) := by
  have e : Γ ⊢[PRAAx] inst1 (sndT (sndT (var 0))) (pairT x (pairT u (pairT y v))) ≐ pairT y v := by
    unfold inst1
    ipra_eval []
  refine le_congr (rank_test K N x (pairT u (pairT y v))) (rank_test L M y v)
    (rank_le_of_retraction (F := encode F) (G := decode G) e ?_)
  unfold retracts
  ipra_enter [hi,ok] with [h] using [subst_retractsVia]
  ipra_rw [test_at] at ok using [subst_inst2]
  ipra_rw [encode_at,test_at,decode_at] using [subst_inst2]
  exact retractsVia_at h hi ok

theorem rank_eq_via (h : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v)
    (g : Γ ⊢[PRAAx] retractsVia L K G F M N y x v u) :
    Γ ⊢[PRAAx] rank K N x ≐ rank L M y :=
  le_antisymm (rank_le_via h) (rank_le_via g)

#print axioms rank_eq_via

end LeanProofs.IPRA.Foundations.FilteredEnumeration
