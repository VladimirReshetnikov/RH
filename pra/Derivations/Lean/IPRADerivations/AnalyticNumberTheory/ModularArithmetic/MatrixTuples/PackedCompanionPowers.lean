import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceNormalization

/-! # One supported companion at every positive multiple of the label degree -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N d t k r A B C z : PTm n}

variable {S D : PTm 2}

theorem singleCompanion_base (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le d M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z) : Γ ⊢[PRAAx] singleCompanion p M d d C := by
  refine singleCompanion_intro (A := C) hp hd (.andI hc (.andI chart.andE₁ (homSupport_self _ _ _ _))) ?_
  unfold onlyCompanion
  ipra_enter [a] with [hp,hd,hm,hc,chart,units] using
    [subst_size,subst_supportedCompanion,subst_rowChart,subst_rightUnits]
  exact supported_companion_eq hp hd hm hc chart units a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂

theorem chosen_only (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le one t)
    (h : Γ ⊢[PRAAx] singleCompanion p M t d C) :
    Γ ⊢[PRAAx] onlyCompanion p M t d (chosenCompanion p M t d C) C := by
  unfold onlyCompanion
  ipra_enter [a] with [hp,ht,h] using [subst_singleCompanion,subst_chosenCompanion,subst_supportedCompanion]
  exact chosen_unique hp ht h a

theorem singleCompanion_step (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one t) (hm : Γ ⊢[PRAAx] le N M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (h : Γ ⊢[PRAAx] singleCompanion p M t d C) : Γ ⊢[PRAAx] singleCompanion p M N d C := by
  have s := chosen_only hp ht h
  have a := chosen_supported hp h
  have b := a.andE₂.andE₁
  have v := splice_hessenberg hp hn (companion_hessenberg chart.andE₁) (companion_hessenberg b)
  refine singleCompanion_intro hp (top_index hn hd)
    (normalized_supported hp v (splice_supported hp hn a.andE₂.andE₂)) ?_
  unfold onlyCompanion
  ipra_enter [q] with [hp,hn,hd,ht,hm,hc,chart,units,b,s] using
    [subst_size,subst_supportedCompanion,subst_rowChart,subst_rightUnits,subst_companion,
     subst_splice,subst_chosenCompanion,subst_normalized,subst_onlyCompanion]
  exact normalized_splice_unique hp hn hd ht hm hc chart units b s q

theorem singleCompanion_succ (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le (d*succ k) M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z) :
    Γ ⊢[PRAAx] singleCompanion p M (d*succ k) d C := by
  ipra_induct_upto k using [subst_singleCompanion]
  · have e := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left d (Common.one_le_succ _))) hm
    ipra_rw [Common.mul_one_right] using [subst_singleCompanion]
    exact singleCompanion_base hp hd e hc chart units
  ipra_step [ih,hj] with [hp,hd,hm,hc,chart,units] using
    [subst_size,subst_singleCompanion,subst_rowChart,subst_rightUnits]
  exact singleCompanion_step hp ((IPRA.mul_succ _ _).eqTrans (IPRA.add_comm _ _)) hd
    (Common.one_le_mul _ _ hd (Common.one_le_succ _))
    (le_trans (mul_le_mul_left _ (Common.succ_le_succ hj)) hm) hc chart units ih

theorem singleCompanion_power (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (hn : Γ ⊢[PRAAx] N ≐ d*r) (hm : Γ ⊢[PRAAx] le N M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z) :
    Γ ⊢[PRAAx] singleCompanion p M N d C := by
  have e := hn.eqTrans (congrMul (.eqRefl _) (Common.pos_of_one_le hr))
  have a := singleCompanion_succ hp hd (le_congr e (.eqRefl _) hm) hc chart units
  ipra_rw [e] using [subst_singleCompanion]
  exact a

#print axioms singleCompanion_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
