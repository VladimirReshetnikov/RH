import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionLift

/-! # Reducing proper-prefix cancellation to the last lift profile

The matrix is the tuple code of r companion blocks. The comparison
data for the lower block can depend on both the prefix and the
choice of the lower-right matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H r b z : PTm n} {f : ZB} {U R : PTm 2}

def companionCases (f : ZB) (U R : PTm 2) (p d H r b z : PTm n) :=
  let t := monus (Syn.shift d * Syn.shift r) (Syn.shift d * Syn.shift b)
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) t) t) ⟶
    companionCase f U R (Syn.shift p) (Syn.shift d) (Syn.shift H)
      (Syn.shift r) (Syn.shift b) (var 0) (Syn.shift z))

def companionTests (f : ZB) (U R : PTm 2) (p d H r z : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift r) ⟶
    companionCases f U R (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift r) (var 0)
      (inputs (Syn.shift p) (Syn.shift d * Syn.shift r) (Syn.shift d)
        (standard (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift r)) (Syn.shift z)))

ipra_subst companionCases [Syn.shift_subst,Syn.subst_shift,subst_companionCase]
ipra_subst companionTests [Syn.shift_subst,Syn.subst_shift,subst_companionCases,subst_inputs,subst_standard]

theorem companion_field (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] field p (d*r) :=
  .andI (base h) (.andI (Common.one_le_mul _ _ h.andE₂.andE₁ hr) (prime_of_test h.andE₁))

theorem companion_blocks (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] companionCases f U R p d H r b z) :
    Γ ⊢[PRAAx] blockCancellation f p (d*r) (d*b) (standard p d H r) z := by
  unfold blockCancellation
  ipra_enter [ht] with [h,hb] using [subst_valid,subst_standard,subst_blockSum,ZT.subst_eq,ZT.subst_ofNat]
  exact companion_sum h hb (e.allOpen.wk.impE ht)

theorem proper_of_companion (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (e : Γ ⊢[PRAAx] companionTests f U R p d H r z) :
    Γ ⊢[PRAAx] properCancellation f p d r (standard p d H r) z := by
  refine proper_of_blocks (companion_field h hr) ?_
  unfold blockTests
  ipra_enter [hb,hj] with [h] using [subst_valid,subst_blockTest,subst_standard]
  refine .andI (copies_stable _ (base h) h.andE₂.andE₁ (le_of_lt hj)) ?_
  have a := (e.allOpen.wk.wk.impE hb).impE hj
  exact companion_blocks h hb a

#print axioms proper_of_companion

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
