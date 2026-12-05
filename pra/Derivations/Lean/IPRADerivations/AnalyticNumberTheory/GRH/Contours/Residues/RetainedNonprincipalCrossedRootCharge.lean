import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCrossedRootCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedGeometry

/-! The actual nonprincipal signed root packet pays the same weighted
bin count as the principal packet. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalCrossedRootCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (count subst_count)
open RetainedCrossedRootBinMask (data mask)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots subst_nonprincipalRoots)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftCommonCharge (chargeDenominator chargeBody count_le_common_charge_at)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedNonprincipalMarkedGeometry (crossed_root_count)
open RetainedPrincipalCrossedRootCharge (weightedCounts weighted_count_paid_of_each_bin)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RetainedRegularSubstitution (subst_strictInterior)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_under {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift,Syn.shift_subst]
  simp

private theorem subst_succ_vars {k : ℕ} (t : PTm k) :
    Syn.subst (fun i => var i.succ) t = Syn.shift t := rfl

/-- Both signs of the actual nonprincipal crossed count are paid by
twenty-eight times the original weighted upper charge. -/
theorem nonprincipal_weighted_count_paid (q ordinal J k H S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let R := nonprincipalRoots q ordinal J k
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶
      (crossingBit (s J) (s S) (s X) (s U) (entry (s R) i) ≐ one ⟶
        strictInterior (s J) (s S) (s X) (s U) (entry (s R) i)))) →
    (Γ ⊢[PRAAx] le (chargeDenominator*(weightedCounts J H S X U R true+weightedCounts J H S X U R false))
      (num 28*weightedChargeMass chargeBody J H q)) := by
  intro R s i strict
  refine weighted_count_paid_of_each_bin q J H S X U R (fun top => .allI (.impI ?_))
  let Δ := lt i (s (succ J)) :: Γ.map Fm.shift
  let R' := nonprincipalRoots (s q) (s ordinal) (s J) (s k)
  have rootShift : s R = R' := by simp only [s,R,R',Syn.shift,subst_nonprincipalRoots]
  have strict' : Δ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift R')) ⟶
      (crossingBit (Syn.shift (s J)) (Syn.shift (s S)) (Syn.shift (s X)) (Syn.shift (s U))
        (entry (Syn.shift R') (var 0)) ≐ one ⟶
        strictInterior (Syn.shift (s J)) (Syn.shift (s S)) (Syn.shift (s X)) (Syn.shift (s U))
          (entry (Syn.shift R') (var 0)))) := by
    rw [← rootShift]
    simpa only [Fm.shift, Fm.subst_all,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_length,subst_entry,
      subst_crossingBit,subst_strictInterior,shift_under,Syn.subst_var,Syn.up_zero,one,PTm.subst_succ,
      PTm.subst_zero,subst_succ_vars,s,i] using strict.shift.wk
  have live : Δ ⊢[PRAAx] le i (s J) := Common.le_of_lt_succ
    (by simpa only [Δ,s,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (succ J))))
  have hq' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have ho' : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [s,Syn.shift,Fm.shift,subst_lt,subst_count] using ho.shift.wk
  have hk' : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_num] using hk.shift.wk
  have count := crossed_root_count (Γ := Δ) (s q) (s ordinal) (s J) (s k) (s S) (s X) (s U) i top
    hq' ho' hk' live (Order.shift_one_le hS).wk
    (by simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hX.shift.wk)
    (by simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_succ] using hU.shift.wk)
    strict'
  have paid := count_le_common_charge_at (s q) i (binCount (mask top) R' (data (s J) (s S) (s X) (s U) R' i))
    (num 14) count
  simpa only [← rootShift] using paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalCrossedRootCharge
