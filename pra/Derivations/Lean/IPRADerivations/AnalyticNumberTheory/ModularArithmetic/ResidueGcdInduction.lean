import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueDescent
import IPRADerivations.Foundations.BoundedInduction

/-! # Vanishing on units determines a rational distribution

Induct on a cutoff for the gcd with N. The induction formula quantifies
only over the N residue representatives. At a nonunit, divide through by
the gcd and descend at its least prime factor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer

open_ipra
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open ExpandingResidueOrbit (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x d t u q e : PTm n}

def units (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ gcd (var 0) (Syn.shift N) ≐ one ⟶
    inst2 f (var 0) (Syn.shift x) ≐ scalarZero)
ipra_subst units [Syn.subst_shift,Syn.shift_subst,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]

theorem unit_at (h : Γ ⊢[PRAAx] units f N x)
    (ht : Γ ⊢[PRAAx] lt t N) (hg : Γ ⊢[PRAAx] gcd t N ≐ one) :
    Γ ⊢[PRAAx] inst2 f t x ≐ scalarZero := by
  ipra_elim h at t with [ht,hg] using [units,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]

private theorem composite (h : Γ ⊢[PRAAx] below f N x d) (hn : Γ ⊢[PRAAx] le one N)
    (hw : Γ ⊢[PRAAx] regular f N x) (law : Γ ⊢[PRAAx] distributes f N x e)
    (he : Γ ⊢[PRAAx] le one e) (hd : Γ ⊢[PRAAx] le two d)
    (eq : Γ ⊢[PRAAx] N ≐ d*q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] value f N x (d*u) ≐ scalarZero := by
  have hq := Common.one_le_of_pos (pos_of_eq_mul (Common.pos_of_one_le hn) eq)
  ipra_rw [eq] at h using [subst_below]
  ipra_rw [eq] at hw using [subst_regular]
  ipra_rw [eq] at law using [subst_distributes]
  ipra_rw [eq] using [subst_value]
  exact prime_step h (le_congr (.eqRefl _) eq hn) (Smooth.K_split hd) (Smooth.cof_lt hd)
    (Common.one_le_of_pos (Smooth.cof_pos hd)) hq (Smooth.lpf_two hd).andE₁ hw law he hu

theorem gcd_step (h : Γ ⊢[PRAAx] below f N x (gcd t N)) (hn : Γ ⊢[PRAAx] le one N)
    (hw : Γ ⊢[PRAAx] regular f N x) (law : Γ ⊢[PRAAx] distributes f N x e)
    (he : Γ ⊢[PRAAx] le one e) (base : Γ ⊢[PRAAx] units f N x) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] inst2 f t x ≐ scalarZero := by
  have pos := Common.pos_of_one_le hn
  have hd := Gcd.gcd_positive_of_right (a := t) pos
  have cuts := Gcd.gcd_dvd_all (Γ := Γ) t N
  ipra_cases lt_or_le one (gcd t N) as [big,small] with [h,hn,hw,law,he,base,ht,pos,hd,cuts]
  · have eq := (Division.div_mod_of_lt pos ht).andE₂.eqSymm.eqTrans
      (rem_of_eq (factor_of_dvd cuts.andE₁))
    exact (congrInst2 f eq (.eqRefl x)).eqTrans
      (composite h hn hw law he big (factor_of_dvd cuts.andE₂) (Gcd.coprime_quotients hd))
  · exact unit_at base ht (le_antisymm small (Common.one_le_of_pos hd))

private theorem extend (h : Γ ⊢[PRAAx] below f N x d) (hn : Γ ⊢[PRAAx] le one N)
    (hw : Γ ⊢[PRAAx] regular f N x) (law : Γ ⊢[PRAAx] distributes f N x e)
    (he : Γ ⊢[PRAAx] le one e) (base : Γ ⊢[PRAAx] units f N x) :
    Γ ⊢[PRAAx] below f N x (succ d) := by
  unfold below
  ipra_enter [ht,hg] with [h,hn,hw,law,he,base] using [subst_below,subst_regular,subst_distributes,
    subst_units,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]
  ipra_scope t _ _ shifting [d,N]
  ipra_cases lt_or_le (gcd t N') d' as [low,high] with [h,hn,hw,law,he,base,ht,hg]
  · exact below_at h ht low
  · have hit := le_antisymm high (Order.le_of_lt_succ hg)
    ipra_rw [hit] at h using [subst_below]
    exact gcd_step h hn hw law he base ht

theorem all_layers (d : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hw : Γ ⊢[PRAAx] regular f N x) (law : Γ ⊢[PRAAx] distributes f N x e)
    (he : Γ ⊢[PRAAx] le one e) (base : Γ ⊢[PRAAx] units f N x) :
    Γ ⊢[PRAAx] below f N x d := by
  ipra_binduct d using [subst_below]
  · unfold below
    ipra_enter [_ht,bad] using [↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]
    exact lt_zero_absurd _ bad
  · ipra_step [ih] with [hn,hw,law,he,base] using [subst_below,subst_regular,
      subst_distributes,subst_units]
    exact extend ih hn hw law he base

theorem vanish (hn : Γ ⊢[PRAAx] le one N)
    (hw : Γ ⊢[PRAAx] regular f N x) (law : Γ ⊢[PRAAx] distributes f N x e)
    (he : Γ ⊢[PRAAx] le one e) (base : Γ ⊢[PRAAx] units f N x) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] inst2 f t x ≐ scalarZero :=
  below_at (all_layers (succ N) hn hw law he base) ht
    (Order.lt_succ_of_le (dvd_le_of_pos (Gcd.gcd_dvd_all t N).andE₂ (Common.pos_of_one_le hn)))

#print axioms unit_at
#print axioms gcd_step
#print axioms all_layers
#print axioms vanish

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer
