import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurTranslate
import IPRADerivations.Combinatorics.WeightedTests.SpreadPowerComparison

/-! # Normalize a cutoff separately on every frame

Within one coset and lattice address, group the terms by frame.
Each term can use its share of the total cutoff on its own frame.
If the total vanishes use one as denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr frame W V K : PTm 2} {N J L R z a h x v y D B i t l r : PTm n}

def portion (tag addr frame V : PTm 2) (N t l r z a h v : PTm n) :=
  mass frame (cell addr (cell tag V)) N r h (pairT l (pairT a (pairT t (pairT z v))))

ipra_subst portion [subst_mass]

def share (tag addr frame W V K : PTm 2) (N z a h x v y D B i : PTm n) :=
  let t := inst2 tag i z
  let l := inst2 addr i a
  let r := inst2 frame i h
  le (positive (portion tag addr frame V N t l r z a h v)*(D*inst2 W i x))
    (B*inst2 K l y*inst2 V i v)

ipra_subst share [subst_positive,subst_portion]

def shares (tag addr frame W V K : PTm 2) (N z a h x v y D B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    share tag addr frame W V K (Syn.shift N) (Syn.shift z) (Syn.shift a) (Syn.shift h)
      (Syn.shift x) (Syn.shift v) (Syn.shift y) (Syn.shift D) (Syn.shift B) (var 0))

ipra_subst shares [Syn.subst_shift,Syn.shift_subst,subst_share]

theorem share_at (p : Γ ⊢[PRAAx] shares tag addr frame W V K N z a h x v y D B)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] share tag addr frame W V K N z a h x v y D B i := by
  ipra_elim p at i with [hi] using [shares,subst_share]

def restrict (tag addr frame V : PTm 2) (i t l r z a h v : PTm n) :=
  inst2 (cell frame (cell addr (cell tag V))) i
    (pairT r (pairT h (pairT l (pairT a (pairT t (pairT z v))))))

ipra_subst restrict

theorem restrict_at (tag addr frame V : PTm 2) (i t l r z a h v : PTm n) :
    Γ ⊢[PRAAx] restrict tag addr frame V i t l r z a h v ≐
      eqb (inst2 frame i h) r * (eqb (inst2 addr i a) l * (eqb (inst2 tag i z) t * inst2 V i v)) := by
  unfold restrict
  ipra_rw [cell_at,cell_at,cell_at]

theorem restricted_share (t l r : PTm n)
    (p : Γ ⊢[PRAAx] share tag addr frame W V K N z a h x v y D B i) :
    Γ ⊢[PRAAx] le (positive (portion tag addr frame V N t l r z a h v)*
      (D*restrict tag addr frame W i t l r z a h x))
      (B*inst2 K l y*restrict tag addr frame V i t l r z a h v) := by
  ipra_rw [restrict_at,restrict_at]
  ipra_rcases eq_or_ne (inst2 tag i z) t as ht | ht with [p]
  · ipra_rcases eq_or_ne (inst2 addr i a) l as hl | hl with [p,ht]
    · ipra_rcases eq_or_ne (inst2 frame i h) r as hr | hr with [p,ht,hl]
      · ipra_rw* [eqb_of_eq ht,eqb_of_eq hl,eqb_of_eq hr,one_mul]
        ipra_rw [← ht,← hl,← hr] using [subst_inst2,subst_positive,subst_portion]
        exact p
      · ipra_rw* [eqb_of_ne hr,zero_mul,mul_zero]
        exact le_refl _
    · ipra_rw* [eqb_of_ne hl,zero_mul,mul_zero]
      exact le_refl _
  · ipra_rw* [eqb_of_ne ht,zero_mul,mul_zero]
    exact le_refl _

#print axioms restricted_share

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
