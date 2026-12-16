import IPRADerivations.Foundations.PackedRowLookup

/-! # Find a matching row in a table of terms with arbitrary parameters -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PackedRows

open_ipra
open BoundedSyntax (pack projections projections_pack subst_pack onRows)
variable {n m : ℕ} {Γ : List (Fm PTm m)}

variable {Δ : List (Fm PTm (n+1))} {K : PTm 2} {N x : PTm n} {key value : PTm (n+1)}

def context (N : PTm n) := pairT N (pack var)

def replaceIndex (j : PTm (n+1)) : Fin (n+1) → PTm (n+1) :=
  Fin.cons j (fun i => var i.succ)

theorem replace_shift (j : PTm (n+1)) (x : PTm n) :
    Syn.subst (replaceIndex j) (Syn.shift x) = Syn.shift x := by
  simp only [replaceIndex,Syn.shift,Syn.subst_subst,Syn.subst_var,Fin.cons_succ]

def keep (K : PTm 2) (x : PTm n) := program (inst2 K (var 0) (Syn.shift x))

def rowDecoder (K : PTm 2) (x : PTm n) (key value : PTm (n+1)) :=
  decoder (keep K x) (program key) (program value)

def matching (K : PTm 2) (N x : PTm n) (key : PTm (n+1)) :=
  select (keep K x) (program key) (Syn.shift N) (Syn.shift (pack var)) key

theorem program_replace (t j : PTm (n+1)) :
    Δ ⊢[PRAAx] inst2 (program t) j (Syn.shift (pack (var : Fin n → PTm n))) ≐
      Syn.subst (replaceIndex j) t := by
  simp only [Syn.shift,subst_pack,Syn.subst_var]
  exact program_at _ _ _

theorem keep_at (K : PTm 2) (x : PTm n) (j : PTm (n+1)) :
    Δ ⊢[PRAAx] inst2 (keep K x) j (Syn.shift (pack (var : Fin n → PTm n))) ≐
      inst2 K j (Syn.shift x) := by
  have h := program_replace (Δ := Δ) (inst2 K (var 0) (Syn.shift x)) j
  simp only [subst_inst2,replace_shift,Syn.subst_var] at h
  exact h

theorem matching_hit (key : PTm (n+1)) (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
    (on : Δ ⊢[PRAAx] neg (inst2 K (var 0) (Syn.shift x) ≐ zero)) :
    let j := matching K N x key
    Δ ⊢[PRAAx] lt j (Syn.shift N) ⋏ neg (inst2 K j (Syn.shift x) ≐ zero) ⋏
      Syn.subst (replaceIndex j) key ≐ key := by
  have e := keep_at (Δ := Δ) K x (var 0)
  have ok := select_hit hi (.impI (on.wk.impE (e.wk.eqSymm.eqTrans .hyp0))) (program_here key)
  exact .andI ok.andE₁ (.andI
    (.impI (ok.andE₂.andE₁.wk.impE ((keep_at K x _).eqTrans .hyp0)))
    ((program_replace key _).eqSymm.eqTrans ok.andE₂.andE₂))

theorem rowDecoder_at (K : PTm 2) (N x : PTm n) (key value : PTm (n+1)) :
    Δ ⊢[PRAAx] inst2 (rowDecoder K x key value) key (Syn.shift (context N)) ≐
      Syn.subst (replaceIndex (matching K N x key)) value := by
  simp only [context,Syn.shift,subst_pairT]
  exact (decoder_at _ _ _ _ _ _).eqTrans (program_replace value _)

#print axioms matching_hit
#print axioms rowDecoder_at

end LeanProofs.IPRA.Foundations.PackedRows
