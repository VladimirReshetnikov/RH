import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAutomaticSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProgramStep

/-! Compute the complement index once for the marked column.
The quotient of the reverse tag by the degree must recover that
index. Hence the slot width is the correct weight for every
orientation of this mark. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassNeighbors (degree)
open SpreadNeighborAtlas (record subst_record owner subst_owner owner_at mark subst_mark mark_at label)
open SpreadNeighborSource (Source copy_at)
open SpreadNeighborWeightedAtlas (width source)
open SpreadNeighborRepresentative (tag below)
open SpreadNeighborDenominator (priced at_class)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def assignment (C : PTm 2) : PTm 2 :=
  inst2 C (mark (var 0)) (pairT (owner (var 0)) (var 1))

def install (A : Program) : Program :=
  {A.compact with base := { A.compact.base with complement := assignment A.base.complement }}

theorem assign_at (C : PTm 2) (d y : PTm n) :
    inst2 (assignment C) d y = inst2 C (mark d) (pairT (owner d) y) := by
  ipra_eval [assignment,subst_mark,subst_owner]

theorem same_class (C : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (assignment C) (record (owner d) (mark d) zero) y ≐
      inst2 (assignment C) d y := by
  rw [assign_at,assign_at]
  exact congrInst2 C (mark_at _ _ _) (congrPairT (owner_at _ _ _) (.eqRefl _))

theorem width_at (C : PTm 2) (S : Source) (d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (width (assignment C) S) (mark d) (pairT (owner d) y) ≐
      succ (pred (inst2 S.amount (inst2 (assignment C) d y) (inst1 S.payload y))) := by
  change Γ ⊢[PRAAx] Syn.subst ![mark d,pairT (owner d) y] (width (assignment C) S) ≐ _
  simp only [width,PTm.subst_zero,subst_record,subst_inst1,subst_inst2,PTm.subst_succ,PTm.subst_pred,
    subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst1,subst_inst2,subst_record]
  exact congrSucc (congrPred (congrInst2 S.amount (same_class C d y) (.eqRefl (inst1 S.payload y))))

variable {A : Program} {x d J i f p : PTm n}

theorem label_quotient (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] inst1 A.labels x ≐ degree p i f)
    (b : Γ ⊢[PRAAx] label A.atlas.atlas d x ≐ tag A.atlas p i f d x) :
    Γ ⊢[PRAAx] SpreadNeighborSource.original A.source (label A.atlas.atlas d x) x ≐
      inst2 A.base.complement d x := by
  have h := Common.pos_of_one_le (SpreadMassNeighbors.positive (Γ := Γ) p i f)
  exact (congrAp2 quoF (.eqRefl _) e).eqTrans
    (div_mod_unique_at h b (below A.atlas p i f d x hp)).andE₁

theorem width_eq (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] inst1 A.labels x ≐ degree p i f)
    (k : Γ ⊢[PRAAx] le one (inst1 A.install.den x))
    (u : Γ ⊢[PRAAx] priced A.install.orders A.install.weights J (inst1 A.install.den x)
      (inst1 previous x))
    (a : Γ ⊢[PRAAx] lt (inst2 A.install.base.complement d x) J)
    (b : Γ ⊢[PRAAx] label A.install.atlas.atlas d x ≐ tag A.install.atlas p i f d x) :
    Γ ⊢[PRAAx] SpreadNeighborAtlas.width A.install.atlas.atlas d x ≐
      inst2 A.install.atlas.atlas.source (label A.install.atlas.atlas d x) x := by
  have m := (at_class u a).andE₂
  have z := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) m.eqSymm k))
  refine (width_at A.base.complement A.install.source d x).eqTrans (z.eqSymm.eqTrans ?_)
  change Γ ⊢[PRAAx] _ ≐ inst2 (SpreadNeighborSource.copy A.install.source A.install.weights)
    (label A.install.atlas.atlas d x) x
  rw [copy_at]
  exact congrInst2 _ (label_quotient (A := A.install) hp e b).eqSymm (.eqRefl _)

#print axioms width_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
