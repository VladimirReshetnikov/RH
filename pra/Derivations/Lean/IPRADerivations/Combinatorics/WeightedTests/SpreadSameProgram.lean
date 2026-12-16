import IPRADerivations.Combinatorics.WeightedTests.SpreadClearedGains
import IPRADerivations.Core.Descent

/-! # Rates for pairs in the same class

A unary configuration gives the common gain, denominator and cost.
The per-pair program T multiplies both the gain and the cost. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameData (e v C : PTm n) := pairT e (pairT v C)

def sameProgram (d T : PTm 2) (config : PTm 1) : Rates :=
  let p := inst1 config (var 1)
  { d := d, e := fstT p*T, R := one, u := sndT (sndT p)*T, v := fstT (sndT p) }

def sameInputs (d T tag : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 d (var 0) (Syn.shift x)) ⋏
    le one (inst2 T (var 0) (Syn.shift x)) ⋏
    le (inst2 tag (var 0) (Syn.shift x)) one)

ipra_subst sameData
ipra_subst sameInputs [Syn.shift_subst,Syn.subst_shift]

theorem sameProgram_at (d T : PTm 2) (i : PTm n) {config : PTm 1} {x e₀ v₀ C : PTm n}
    (hcfg : Γ ⊢[PRAAx] inst1 config x ≐ sameData e₀ v₀ C) :
    let r := sameProgram d T config
    Γ ⊢[PRAAx] inst2 r.e i x ≐ e₀*inst2 T i x ⋏ inst2 r.R i x ≐ one ⋏
      inst2 r.u i x ≐ C*inst2 T i x ⋏ inst2 r.v i x ≐ v₀ := by
  simp only [sameProgram,inst2,PTm.subst_mul,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_one,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  unfold sameData at hcfg
  ipra_rw* [hcfg,fst_pair,snd_pair]
  exact .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)))

theorem sameRows_program (d T tag : PTm 2) (config : PTm 1) (N x e₀ v₀ C : PTm n)
    (hcfg : Γ ⊢[PRAAx] inst1 config x ≐ sameData e₀ v₀ C)
    (hv : Γ ⊢[PRAAx] le one v₀) (rows : Γ ⊢[PRAAx] sameInputs d T tag N x) :
    Γ ⊢[PRAAx] (sameProgram d T config).sameRows tag N x e₀ v₀ C := by
  unfold sameRows
  ipra_enter [hi] with [hcfg,hv] using [subst_sameData,subst_inst1,subst_inst2,subst_sameAt]
  have row := rows.allOpen.wk.impE hi
  have read := sameProgram_at d T (var 0) hcfg
  ipra_rcases read as ⟨he,hR,hu,hv'⟩
  refine .andI (le_congr (.eqRefl _) hv'.eqSymm hv) (.andI row.andE₁ ?_)
  refine sameAt_intro hR row.andE₂.andE₂ row.andE₂.andE₁ he ?_
  ipra_rw [hu,hv']
  exact le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (le_refl _)

#print axioms sameProgram_at
#print axioms sameRows_program

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
