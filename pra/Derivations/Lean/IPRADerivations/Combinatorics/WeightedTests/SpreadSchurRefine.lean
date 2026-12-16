import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurPortions

/-! # Replacing frame identities by bounded codes

A code needs to distinguish frames only among terms in the same
coset at the same lattice address. It may split one frame into
several codes since the cutoff denominator can only decrease. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr frame W V K : PTm 2} {N J L R z a h x v y D B i t l r : PTm n}

variable {F : PTm 2} {u j : PTm n}

def refinesAt (tag addr frame F : PTm 2) (N z a h u i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 tag (var 0) (Syn.shift z) ≐ inst2 tag (Syn.shift i) (Syn.shift z) ⟶
    inst2 addr (var 0) (Syn.shift a) ≐ inst2 addr (Syn.shift i) (Syn.shift a) ⟶
    inst2 frame (var 0) (Syn.shift h) ≐ inst2 frame (Syn.shift i) (Syn.shift h) ⟶
    inst2 F (var 0) (Syn.shift u) ≐ inst2 F (Syn.shift i) (Syn.shift u))

def refines (tag addr frame F : PTm 2) (N z a h u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ refinesAt tag addr frame F
    (Syn.shift N) (Syn.shift z) (Syn.shift a) (Syn.shift h) (Syn.shift u) (var 0))

ipra_subst refinesAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst refines [Syn.shift_subst,Syn.subst_shift,subst_refinesAt]

theorem identify (hF : Γ ⊢[PRAAx] refines tag addr frame F N z a h u)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ht : Γ ⊢[PRAAx] inst2 tag j z ≐ inst2 tag i z)
    (ha : Γ ⊢[PRAAx] inst2 addr j a ≐ inst2 addr i a)
    (hf : Γ ⊢[PRAAx] inst2 frame j h ≐ inst2 frame i h) :
    Γ ⊢[PRAAx] inst2 F j u ≐ inst2 F i u := by
  have p : Γ ⊢[PRAAx] refinesAt tag addr frame F N z a h u i := by
    ipra_elim hF at i with [hi] using [refines,subst_refinesAt]
  ipra_elim p at j with [hj,ht,ha,hf] using [refinesAt,subst_inst2]

theorem refine_point (V : PTm 2) (v : PTm n)
    (hF : Γ ⊢[PRAAx] refines tag addr frame F N z a h u)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le
      (restrict tag addr frame V j (inst2 tag i z) (inst2 addr i a) (inst2 frame i h) z a h v)
      (restrict tag addr F V j (inst2 tag i z) (inst2 addr i a) (inst2 F i u) z a u v) := by
  ipra_rw [restrict_at,restrict_at]
  ipra_rcases eq_or_ne (inst2 tag j z) (inst2 tag i z) as ht | ht with [hF,hi,hj]
  · ipra_rcases eq_or_ne (inst2 addr j a) (inst2 addr i a) as ha | ha with [hF,hi,hj,ht]
    · ipra_rcases eq_or_ne (inst2 frame j h) (inst2 frame i h) as hf | hf with [hF,hi,hj,ht,ha]
      · ipra_rw [eqb_of_eq hf,eqb_of_eq (identify hF hi hj ht ha hf)]
        exact le_refl _
      · ipra_rw [eqb_of_ne hf,zero_mul]
        exact zero_le _
    · ipra_rw* [eqb_of_ne ha,zero_mul,mul_zero]
      exact le_refl _
  · ipra_rw* [eqb_of_ne ht,zero_mul,mul_zero]
    exact le_refl _

theorem refine_portion (V : PTm 2) (v : PTm n)
    (hF : Γ ⊢[PRAAx] refines tag addr frame F N z a h u)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le
      (portion tag addr frame V N (inst2 tag i z) (inst2 addr i a) (inst2 frame i h) z a h v)
      (portion tag addr F V N (inst2 tag i z) (inst2 addr i a) (inst2 F i u) z a u v) := by
  unfold portion mass
  ipra_sum_lin on N [hj] with [hF,hi] using [subst_refines,subst_inst2]
  exact refine_point _ _ hF hi hj

#print axioms refine_portion

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
