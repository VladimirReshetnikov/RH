import IPRADerivations.Foundations.PackedRowTerms
import IPRADerivations.Foundations.FilteredKeyLookup

/-! # Read a value from an enabled row with the requested key -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PackedRows

open_ipra
open BoundedSyntax (pack projections projections_pack subst_pack onRows)
variable {n m : ℕ} {Γ : List (Fm PTm m)}

open FiniteKeyLookup (lookup subst_lookup)
open FilteredKeyLookup (tagged tagged_at)

variable {K key value : PTm 2} {N x a i : PTm m}

def select (K key : PTm 2) (N x a : PTm m) :=
  lookup (tagged K key) N x (pairT zero a)



/-- The second argument packs the length and table parameters. -/
def decoder (K key value : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  inst2 value (select K key (fstT (var 1)) x (var 0)) x

theorem decoder_at (K key value : PTm 2) (N x a : PTm m) :
    Γ ⊢[PRAAx] inst2 (decoder K key value) a (pairT N x) ≐
      inst2 value (select K key N x a) x := by
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT N x] (decoder K key value) ≐ _
  simp only [decoder,select,subst_inst2,subst_lookup,subst_pairT,PTm.subst_zero,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_lookup,subst_pairT]

theorem select_hit (hi : Γ ⊢[PRAAx] lt i N)
    (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) (e : Γ ⊢[PRAAx] inst2 key i x ≐ a) :
    let j := select K key N x a
    Γ ⊢[PRAAx] lt j N ⋏ neg (inst2 K j x ≐ zero) ⋏ inst2 key j x ≐ a := by
  have at_i : Γ ⊢[PRAAx] inst2 (tagged K key) i x ≐ pairT zero a := by
    rw [tagged_at]
    ipra_rw [eqb_of_ne on,e]
  have h := FiniteKeyLookup.hit hi at_i
  have hit := h.andE₂
  rw [tagged_at] at hit
  have left := (fst_pair (Γ := Γ) _ _).eqSymm.eqTrans
    ((congrFst hit).eqTrans (fst_pair _ _))
  have right := (snd_pair (Γ := Γ) _ _).eqSymm.eqTrans
    ((congrSnd hit).eqTrans (snd_pair _ _))
  exact .andI h.andE₁ (.andI (.impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans left.wk))) right)

#print axioms decoder_at
#print axioms select_hit

end LeanProofs.IPRA.Foundations.PackedRows
